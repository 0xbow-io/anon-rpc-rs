use std::future::{Future, poll_fn};
use std::pin::pin;
use std::sync::Arc;
use std::task::Poll;

use http1::{AwaitingHead, Body, HeadRead, write_request_head};
use poll_loop::{ByteStream, Net, NetError};
use tls_stream::{TlsConfig, TlsStream};

use crate::bounds::{CONNECT_MS_MAX, READ_BYTES, RESPONSE_BYTES_MAX};

pub(crate) const PORT: u16 = 443;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Method {
    Get,
    Post,
}

impl Method {
    fn name(self) -> &'static str {
        match self {
            Method::Get => "GET",
            Method::Post => "POST",
        }
    }
}

pub(crate) struct Request<'a> {
    pub method: Method,
    pub path: &'a str,
    pub content_type: Option<&'a str>,
    pub body: &'a [u8],
    pub timeout_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Response {
    pub status: u16,
    pub content_type: Option<String>,
    pub body: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum HttpsError {
    Net(NetError),
    Tls(String),
    Protocol(&'static str),
    Timeout,
}

type Tls = TlsStream<Box<dyn ByteStream>>;

pub struct Conn {
    host: String,
    stream: Option<Tls>,
}

pub(crate) async fn within<T>(
    net: &Arc<dyn Net>,
    deadline_ms: u64,
    work: impl Future<Output = Result<T, HttpsError>>,
) -> Result<T, HttpsError> {
    let mut work = pin!(work);
    let mut timer = net.sleep_until_ms(deadline_ms);
    poll_fn(|cx| {
        if let Poll::Ready(done) = work.as_mut().poll(cx) {
            return Poll::Ready(done);
        }
        match timer.as_mut().poll(cx) {
            Poll::Ready(_) => Poll::Ready(Err(HttpsError::Timeout)),
            Poll::Pending => Poll::Pending,
        }
    })
    .await
}

async fn open(net: &Arc<dyn Net>, tls: &Arc<TlsConfig>, host: &str) -> Result<Tls, HttpsError> {
    let addresses = net.resolve(host, PORT).await.map_err(HttpsError::Net)?;
    let mut last = HttpsError::Net(NetError::Resolve);
    for address in addresses.into_iter().take(crate::bounds::ADDRESSES_MAX) {
        match net.connect(address).await {
            Ok(stream) => {
                return tls_stream::connect(tls, host, stream, net)
                    .await
                    .map_err(|error| HttpsError::Tls(format!("{error:?}")));
            }
            Err(error) => last = HttpsError::Net(error),
        }
    }
    Err(last)
}

async fn write_all<S: ByteStream>(stream: &mut S, mut bytes: &[u8]) -> Result<(), HttpsError> {
    // Bound: each turn writes at least one byte or returns the error.
    while !bytes.is_empty() {
        let written = poll_fn(|cx| stream.poll_write(cx, bytes))
            .await
            .map_err(HttpsError::Net)?;
        if written == 0 {
            return Err(HttpsError::Protocol("the connection took no bytes"));
        }
        bytes = bytes.get(written..).unwrap_or_default();
    }
    Ok(())
}

fn head_bytes(host: &str, request: &Request<'_>) -> Result<Vec<u8>, HttpsError> {
    let length = request.body.len().to_string();
    let mut headers: Vec<(&str, &[u8])> = vec![("Host", host.as_bytes())];
    if let Some(kind) = request.content_type {
        headers.push(("Content-Type", kind.as_bytes()));
    }
    if request.method == Method::Post {
        headers.push(("Content-Length", length.as_bytes()));
    }
    headers.push(("Accept", b"*/*"));
    let mut out = Vec::new();
    write_request_head(&mut out, request.method.name(), request.path, &headers)
        .map_err(|_| HttpsError::Protocol("the request head is malformed"))?;
    out.extend_from_slice(request.body);
    Ok(out)
}

async fn read_response<S: ByteStream>(
    stream: &mut S,
    method: Method,
    input: &mut Vec<u8>,
) -> Result<(Response, bool), HttpsError> {
    let mut buf = vec![0u8; READ_BYTES];
    let mut awaiting = AwaitingHead::for_method(method.name());
    // Bound: the head is at most `HEAD_BYTES_MAX`, and each turn reads more bytes or fails.
    let (head, mut body) = loop {
        match awaiting
            .read(input)
            .map_err(|_| HttpsError::Protocol("the response head is malformed"))?
        {
            HeadRead::More(next) => awaiting = next,
            HeadRead::Interim { next, used_bytes } => {
                input.drain(..used_bytes);
                awaiting = next;
                continue;
            }
            HeadRead::Final {
                head,
                body,
                used_bytes,
            } => {
                input.drain(..used_bytes);
                break (head, body);
            }
        }
        if read_more(stream, &mut buf, input).await? == 0 {
            return Err(HttpsError::Net(NetError::Reset));
        }
    };
    let content_type = head
        .values("content-type")
        .next()
        .map(|value| String::from_utf8_lossy(value).into_owned());
    let mut out = Vec::new();
    // Bound: the body is at most `RESPONSE_BYTES_MAX`, and each turn reads more bytes or ends.
    let keep_alive = loop {
        let reader = match body {
            Body::Done(end) => break end.keep_alive,
            Body::More(reader) => reader,
        };
        let (next, used) = reader
            .read(input, &mut out)
            .map_err(|_| HttpsError::Protocol("the response body is malformed"))?;
        input.drain(..used);
        if out.len() > RESPONSE_BYTES_MAX {
            return Err(HttpsError::Protocol("the response body is too long"));
        }
        body = next;
        if let Body::More(reader) = &body
            && input.is_empty()
            && read_more(stream, &mut buf, input).await? == 0
        {
            let reader = reader.clone();
            let _ended = reader
                .close()
                .map_err(|_| HttpsError::Protocol("the response body was cut short"))?;
            break false;
        }
    };
    let response = Response {
        status: head.status,
        content_type,
        body: out,
    };
    Ok((response, keep_alive))
}

async fn read_more<S: ByteStream>(
    stream: &mut S,
    buf: &mut [u8],
    input: &mut Vec<u8>,
) -> Result<usize, HttpsError> {
    let read = poll_fn(|cx| stream.poll_read(cx, buf))
        .await
        .map_err(HttpsError::Net)?;
    input.extend_from_slice(buf.get(..read).unwrap_or_default());
    if input.len() > RESPONSE_BYTES_MAX {
        return Err(HttpsError::Protocol("the response is too long"));
    }
    Ok(read)
}

async fn write_requests<S: ByteStream>(
    stream: &mut S,
    host: &str,
    requests: &[Request<'_>],
) -> Result<(), HttpsError> {
    for request in requests {
        write_all(stream, &head_bytes(host, request)?).await?;
    }
    Ok(())
}

async fn exchange<S: ByteStream>(
    stream: &mut S,
    host: &str,
    requests: &[Request<'_>],
    responses: &mut Vec<Response>,
) -> Result<bool, HttpsError> {
    let written = write_requests(stream, host, requests).await;
    let mut input = Vec::new();
    for request in requests {
        let (response, keep_alive) = read_response(stream, request.method, &mut input).await?;
        responses.push(response);
        if !keep_alive {
            return Ok(false);
        }
    }
    written.map(|()| input.is_empty())
}

pub(crate) async fn send_over<S, O, F>(
    kept: &mut Option<S>,
    open: O,
    net: &Arc<dyn Net>,
    host: &str,
    requests: &[Request<'_>],
) -> (Vec<Response>, Option<HttpsError>)
where
    S: ByteStream,
    O: Fn() -> F,
    F: Future<Output = Result<S, HttpsError>>,
{
    let timeout_ms = requests.iter().map(|request| request.timeout_ms).max();
    let deadline = net.now_ms() + timeout_ms.unwrap_or(0);
    let mut responses = Vec::new();
    let mut replaced = false;
    // Bound: each turn answers at least one request, except one that replaces a lost connection.
    while let Some(waiting) = requests.get(responses.len()..)
        && !waiting.is_empty()
    {
        let mut stream = match kept.take() {
            Some(stream) => stream,
            None => match within(net, net.now_ms() + CONNECT_MS_MAX, open()).await {
                Ok(stream) => stream,
                Err(error) => return (responses, Some(error)),
            },
        };
        let before = responses.len();
        let exchanged = exchange(&mut stream, host, waiting, &mut responses);
        match within(net, deadline, exchanged).await {
            Ok(true) => *kept = Some(stream),
            Ok(false) => {}
            Err(HttpsError::Net(_) | HttpsError::Tls(_))
                if (!replaced || responses.len() > before)
                    && !sim_canary!("closed-gateway-connection-fails-the-packets") =>
            {
                replaced |= responses.len() == before;
            }
            Err(error) => return (responses, Some(error)),
        }
    }
    (responses, None)
}

impl Conn {
    pub(crate) fn new(host: &str) -> Conn {
        Conn {
            host: String::from(host),
            stream: None,
        }
    }

    pub(crate) async fn send_all(
        &mut self,
        net: &Arc<dyn Net>,
        tls: &Arc<TlsConfig>,
        requests: &[Request<'_>],
    ) -> (Vec<Response>, Option<HttpsError>) {
        let host = self.host.as_str();
        send_over(
            &mut self.stream,
            || open(net, tls, host),
            net,
            host,
            requests,
        )
        .await
    }

    pub(crate) async fn send(
        &mut self,
        net: &Arc<dyn Net>,
        tls: &Arc<TlsConfig>,
        request: Request<'_>,
    ) -> Result<Response, HttpsError> {
        let (mut responses, error) = self.send_all(net, tls, &[request]).await;
        responses
            .pop()
            .ok_or_else(|| error.unwrap_or(HttpsError::Timeout))
    }
}
