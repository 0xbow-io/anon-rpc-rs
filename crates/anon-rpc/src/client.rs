use std::{
    future::{Future, poll_fn},
    io,
    pin::Pin,
    pin::pin,
    task::{Context, Poll, Waker},
};

use channel::{mpsc, oneshot};
use poll_loop::{ByteStream, NetError};

use crate::{Body, Error, ErrorCode, Headers, body::Stream, message::Parts};

pub(crate) const READ_BYTES: usize = 16 * 1024;
pub(crate) const INTERIM_MAX: u32 = 16;
pub(crate) const CHUNKS_MAX: u32 = 8;
const WRITE_BYTES_MAX: usize = 64 * 1024;

const _: () = assert!(READ_BYTES <= http1::HEAD_BYTES_MAX && CHUNKS_MAX > 0);

pub(crate) struct Conn {
    pub(crate) stream: Box<dyn ByteStream>,
    pub(crate) since_ms: u64,
}

impl Conn {
    pub(crate) fn is_open(&mut self) -> bool {
        let mut cx = Context::from_waker(Waker::noop());
        let mut probe = [0_u8; 1];
        matches!(self.stream.poll_read(&mut cx, &mut probe), Poll::Pending)
    }
}

pub(crate) struct Head<'r> {
    pub(crate) method: &'r str,
    pub(crate) target: &'r str,
    pub(crate) authority: &'r str,
    pub(crate) headers: &'r Headers,
}

pub(crate) async fn send(conn: &mut Conn, head: &Head<'_>, body: &mut Body) -> Result<(), Error> {
    let mut out = Vec::new();
    let mut fields: Vec<(&str, &[u8])> = vec![("host", head.authority.as_bytes())];
    fields.extend(head.headers.iter().filter(|(name, _)| !is_framing(name)));
    let length;
    match body.exact_len() {
        Some(0) if !needs_length(head.method) => {}
        Some(bytes) => {
            length = bytes.to_string();
            fields.push(("content-length", length.as_bytes()));
        }
        None => fields.push(("transfer-encoding", b"chunked")),
    }
    http1::write_request_head(&mut out, head.method, head.target, &fields)
        .map_err(|_| Error::new(ErrorCode::Unsupported, "invalid request head"))?;
    match body.full() {
        Some(bytes) if bytes.len() <= WRITE_BYTES_MAX - out.len().min(WRITE_BYTES_MAX) => {
            out.extend_from_slice(bytes);
            write_all(conn, &out).await
        }
        Some(bytes) => {
            write_all(conn, &out).await?;
            write_all(conn, bytes).await
        }
        None => {
            write_all(conn, &out).await?;
            send_chunked(conn, body).await
        }
    }
}

fn is_framing(name: &str) -> bool {
    ["host", "content-length", "transfer-encoding", "connection"]
        .iter()
        .any(|framing| name.eq_ignore_ascii_case(framing))
}

fn needs_length(method: &str) -> bool {
    matches!(method, "POST" | "PUT" | "PATCH")
}

async fn send_chunked(conn: &mut Conn, body: &mut Body) -> Result<(), Error> {
    let mut out = Vec::new();
    // Bound: each turn writes one chunk of a stream that its source ends.
    while let Some(chunk) = body.next_chunk().await {
        let chunk =
            chunk.map_err(|_| Error::new(ErrorCode::NetworkError, "request body stream failed"))?;
        out.clear();
        http1::write_chunk(&mut out, &chunk);
        write_all(conn, &out).await?;
    }
    out.clear();
    http1::write_last_chunk(&mut out);
    write_all(conn, &out).await
}

async fn write_all(conn: &mut Conn, mut bytes: &[u8]) -> Result<(), Error> {
    // Bound: each turn writes at least one byte of `bytes`.
    while !bytes.is_empty() {
        let written = poll_fn(|cx| conn.stream.poll_write(cx, bytes))
            .await
            .map_err(net_error)?;
        if written == 0 {
            return Err(Error::new(
                ErrorCode::NetworkError,
                "HTTP: connection closed",
            ));
        }
        bytes = bytes.get(written..).unwrap_or_default();
    }
    Ok(())
}

pub(crate) struct Answer {
    pub(crate) status: u16,
    pub(crate) headers: Headers,
    pub(crate) body: http1::Body,
    pub(crate) rest: Vec<u8>,
}

pub(crate) async fn receive(conn: &mut Conn, method: &str) -> Result<Answer, Error> {
    let mut reader = http1::AwaitingHead::for_method(method);
    let mut buffer = Vec::new();
    let mut interim: u32 = 0;
    // Bound: the head is at most HEAD_BYTES_MAX, and at most INTERIM_MAX interim heads come first.
    loop {
        match reader.read(&buffer).map_err(head_error)? {
            http1::HeadRead::More(same) => {
                reader = same;
                if read_more(conn, &mut buffer).await? == 0 {
                    return Err(Error::new(
                        ErrorCode::NetworkError,
                        "HTTP: connection closed before the response head",
                    ));
                }
            }
            http1::HeadRead::Interim { next, used_bytes } => {
                interim += 1;
                if interim > INTERIM_MAX {
                    return Err(Error::new(
                        ErrorCode::ProtocolError,
                        "HTTP: too many interim responses",
                    ));
                }
                buffer.drain(..used_bytes);
                reader = next;
            }
            http1::HeadRead::Final {
                head,
                body,
                used_bytes,
            } => {
                buffer.drain(..used_bytes);
                return Ok(Answer {
                    status: head.status,
                    headers: answer_headers(&head)?,
                    body,
                    rest: buffer,
                });
            }
        }
    }
}

fn answer_headers(head: &http1::ResponseHead) -> Result<Headers, Error> {
    let mut headers = Headers::new();
    for (name, value) in head.headers() {
        headers
            .append(name, value)
            .map_err(|_| Error::new(ErrorCode::ProtocolError, "HTTP: invalid response header"))?;
    }
    Ok(headers)
}

async fn read_more(conn: &mut Conn, buffer: &mut Vec<u8>) -> Result<usize, Error> {
    let start = buffer.len();
    buffer.resize(start + READ_BYTES, 0);
    let read = poll_fn(|cx| {
        let window = buffer.get_mut(start..).unwrap_or_default();
        conn.stream.poll_read(cx, window)
    })
    .await;
    let read = read.map_err(net_error)?;
    buffer.truncate(start + read);
    Ok(read)
}

pub(crate) fn parts(answer: &Answer, url: String) -> Parts {
    Parts {
        status: answer.status,
        headers: answer.headers.clone(),
        url,
    }
}

pub(crate) struct Pump {
    pub(crate) chunks: mpsc::Sender<Result<Vec<u8>, Error>>,
    pub(crate) ended: oneshot::Sender<Error>,
}

pub(crate) fn incoming() -> (Pump, Body) {
    let (chunks, receiver) = mpsc::channel(CHUNKS_MAX);
    let (ended, ending) = oneshot::channel();
    let body = Body::chunks(Box::pin(Incoming {
        chunks: receiver,
        ending: Some(ending),
    }));
    (Pump { chunks, ended }, body)
}

struct Incoming {
    chunks: mpsc::Receiver<Result<Vec<u8>, Error>>,
    ending: Option<oneshot::Receiver<Error>>,
}

impl Stream for Incoming {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let this = self.get_mut();
        if let Some(ending) = this.ending.as_mut()
            && let Poll::Ready(ended) = Pin::new(ending).poll(cx)
        {
            this.ending = None;
            if let Ok(error) = ended {
                return Poll::Ready(Some(Err(error)));
            }
        }
        this.chunks.poll_recv(cx)
    }
}

pub(crate) enum Halt {
    Terminated(Error),
    Dropped,
}

pub(crate) async fn guarded<F: Future>(
    work: F,
    term: &mut oneshot::Receiver<Error>,
    mut dropped: impl FnMut(&mut Context<'_>) -> bool,
) -> Result<F::Output, Halt> {
    let mut work = pin!(work);
    poll_fn(|cx| {
        if let Poll::Ready(ended) = Pin::new(&mut *term).poll(cx) {
            return Poll::Ready(Err(Halt::Terminated(
                ended.unwrap_or_else(|_| Error::closed()),
            )));
        }
        if dropped(cx) {
            return Poll::Ready(Err(Halt::Dropped));
        }
        work.as_mut().poll(cx).map(Ok)
    })
    .await
}

pub(crate) enum Pumped {
    Reusable(Conn),
    Spent,
}

pub(crate) async fn pump(
    mut conn: Conn,
    mut body: http1::Body,
    mut buffer: Vec<u8>,
    mut pump: Pump,
    term: &mut oneshot::Receiver<Error>,
) -> Pumped {
    // Bound: each turn takes the bytes of one read, and the body or the peer ends the stream.
    loop {
        let reader = match body {
            http1::Body::Done(end) => {
                return if end.keep_alive && buffer.is_empty() {
                    Pumped::Reusable(conn)
                } else {
                    Pumped::Spent
                };
            }
            http1::Body::More(reader) => reader,
        };
        let mut data = Vec::new();
        let read = reader.read(&buffer, &mut data);
        let (next, used) = match read {
            Ok(read) => read,
            Err(error) => {
                deliver(&mut pump, Err(body_error(error)), term).await;
                return Pumped::Spent;
            }
        };
        buffer.drain(..used);
        body = next;
        if !data.is_empty() && !deliver(&mut pump, Ok(data), term).await {
            return Pumped::Spent;
        }
        if matches!(body, http1::Body::More(_)) && buffer.is_empty() {
            let ended = &mut pump.ended;
            let read = guarded(read_more(&mut conn, &mut buffer), term, |cx| {
                ended.poll_canceled(cx).is_ready()
            })
            .await;
            body = match read {
                Ok(Ok(0)) => close(body, &mut pump, term).await,
                Ok(Ok(_)) => body,
                Ok(Err(error)) => {
                    deliver(&mut pump, Err(error), term).await;
                    return Pumped::Spent;
                }
                Err(halt) => {
                    halted(pump, halt);
                    return Pumped::Spent;
                }
            };
            if matches!(body, http1::Body::Done(_)) {
                return Pumped::Spent;
            }
        }
    }
}

fn halted(pump: Pump, halt: Halt) {
    if let Halt::Terminated(error) = halt {
        let _ = pump.ended.send(error);
    }
}

async fn close(
    body: http1::Body,
    pump: &mut Pump,
    term: &mut oneshot::Receiver<Error>,
) -> http1::Body {
    let http1::Body::More(reader) = body else {
        return body;
    };
    match reader.close() {
        Ok(end) => http1::Body::Done(end),
        Err(error) => {
            deliver(pump, Err(body_error(error)), term).await;
            http1::Body::Done(http1::BodyEnd { keep_alive: false })
        }
    }
}

async fn deliver(
    pump: &mut Pump,
    item: Result<Vec<u8>, Error>,
    term: &mut oneshot::Receiver<Error>,
) -> bool {
    let mut item = Some(item);
    let chunks = &pump.chunks;
    let ended = &mut pump.ended;
    let sent = poll_fn(|cx| {
        if let Poll::Ready(stop) = Pin::new(&mut *term).poll(cx) {
            return Poll::Ready(Err(stop.unwrap_or_else(|_| Error::closed())));
        }
        if ended.poll_canceled(cx).is_ready() {
            return Poll::Ready(Ok(false));
        }
        chunks.poll_send(&mut item, cx).map(|sent| Ok(sent.is_ok()))
    })
    .await;
    match sent {
        Ok(sent) => sent,
        Err(error) => {
            let (ended, _) = oneshot::channel();
            let ended = std::mem::replace(&mut pump.ended, ended);
            let _ = ended.send(error);
            false
        }
    }
}

pub(crate) fn net_error(error: NetError) -> Error {
    match error {
        NetError::Io(io::ErrorKind::InvalidData) => {
            Error::new(ErrorCode::ProtocolError, "TLS: the peer broke the protocol")
        }
        NetError::Timeout => Error::new(ErrorCode::NetworkError, "HTTP: the connection timed out"),
        NetError::Reset => Error::new(ErrorCode::NetworkError, "HTTP: connection reset"),
        NetError::Shutdown => Error::closed(),
        other => Error::new(ErrorCode::NetworkError, format!("HTTP: {other:?}")),
    }
}

fn head_error(error: http1::HeadError) -> Error {
    let message = match error {
        http1::HeadError::TooLarge => "HTTP: the response head is too large",
        _ => "HTTP: invalid response head",
    };
    Error::new(ErrorCode::ProtocolError, message)
}

fn body_error(error: http1::BodyError) -> Error {
    match error {
        http1::BodyError::Truncated => Error::new(
            ErrorCode::NetworkError,
            "HTTP: connection closed before the body ended",
        ),
        http1::BodyError::Chunked(_) => {
            Error::new(ErrorCode::ProtocolError, "HTTP: invalid chunked body")
        }
    }
}
