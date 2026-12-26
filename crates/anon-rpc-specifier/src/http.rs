use std::{cell::OnceCell, future::poll_fn, net::SocketAddr, sync::Arc};

use http_url::{Host, ParseError, Url};
use poll_loop::{ByteStream, Net, NetError};
use tls_stream::TlsConfig;

use crate::exec::within;

pub(crate) const BODY_BYTES_MAX: usize = 16 * 1024 * 1024;
pub(crate) const TIMEOUT_MS: u64 = 60_000;
pub(crate) const REDIRECTS_MAX: u32 = 20;
const READ_BYTES: usize = 16 * 1024;
const INBOX_BYTES_MAX: usize = http1::HEAD_BYTES_MAX + READ_BYTES;
const INTERIM_MAX: u32 = 16;

const _: () = assert!(READ_BYTES <= http1::HEAD_BYTES_MAX);
const _: () = assert!(TIMEOUT_MS.is_multiple_of(1000));

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Follow {
    Never,
    Fetch,
}

pub(crate) struct Request<'a> {
    pub(crate) method: &'a str,
    pub(crate) url: &'a str,
    pub(crate) headers: &'a [(&'a str, &'a [u8])],
    pub(crate) body: &'a [u8],
    pub(crate) cap_bytes: usize,
    pub(crate) follow: Follow,
}

pub(crate) struct Answer {
    pub(crate) status: u16,
    pub(crate) body: Vec<u8>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Origin {
    https: bool,
    host: String,
    port: u16,
}

pub(crate) struct Http {
    net: Arc<dyn Net>,
    tls: OnceCell<Result<Arc<TlsConfig>, String>>,
    idle: std::cell::Cell<Option<(Origin, Conn)>>,
}

pub(crate) fn parse_url(text: &str) -> Result<Url, String> {
    Url::parse(text).map_err(|error| match error {
        ParseError::Scheme => {
            let scheme = text.split_once(':').map_or(text, |(scheme, _)| scheme);
            format!(
                "unsupported URL scheme {}",
                scheme.trim().to_ascii_lowercase()
            )
        }
        other => format!("invalid URL: {other}"),
    })
}

fn origin(url: &Url) -> Origin {
    Origin {
        https: url.is_https(),
        host: match url.host() {
            Host::Ipv6(address) => address.to_string(),
            Host::Domain(_) | Host::Ipv4(_) => url.host_str().to_owned(),
        },
        port: url.port_or_default(),
    }
}

impl Http {
    pub(crate) fn new(net: Arc<dyn Net>) -> Http {
        Http {
            net,
            tls: OnceCell::new(),
            idle: std::cell::Cell::new(None),
        }
    }

    pub(crate) fn net(&self) -> &Arc<dyn Net> {
        &self.net
    }

    fn tls(&self) -> Result<Arc<TlsConfig>, String> {
        self.tls
            .get_or_init(|| TlsConfig::mozilla().map_err(|e| format!("TLS configuration: {e}")))
            .clone()
    }

    pub(crate) async fn exchange(&self, request: &Request<'_>) -> Result<Answer, String> {
        let mut url = parse_url(request.url)?;
        let mut method = request.method;
        let mut body = request.body;
        for _ in 0..=REDIRECTS_MAX {
            let attempt = self.attempt(method, &url, request.headers, body, request.cap_bytes);
            let (status, location, answer) = within(&*self.net, TIMEOUT_MS, attempt)
                .await
                .ok_or_else(|| format!("no response within {}s", TIMEOUT_MS / 1000))??;
            let location = match location {
                Some(location) if is_redirect(status) && request.follow == Follow::Fetch => {
                    location
                }
                _ => {
                    return Ok(Answer {
                        status,
                        body: answer,
                    });
                }
            };
            let location = String::from_utf8(location)
                .map_err(|_| "invalid redirect: the location is not UTF-8".to_owned())?;
            url = url
                .join(&location)
                .map_err(|e| format!("invalid redirect: {e}"))?;
            if redirects_to_get(status, method) {
                method = "GET";
                body = &[];
            }
        }
        Err("too many redirects".to_owned())
    }

    async fn attempt(
        &self,
        method: &str,
        url: &Url,
        headers: &[(&str, &[u8])],
        body: &[u8],
        cap_bytes: usize,
    ) -> Result<(u16, Option<Vec<u8>>, Vec<u8>), String> {
        let origin = origin(url);
        let reused = match self.idle.take() {
            Some((idle, mut conn)) if idle == origin => conn.is_open().then_some(conn),
            _ => None,
        };
        let conn = match reused {
            Some(conn) => conn,
            None => Conn::open(self, &origin).await?,
        };
        let head = request_head(method, url, headers, body)?;
        let sent = conn.send(&head, body).await?;
        let (status, location, receiving) = sent.head(method).await?;
        let (answer, reusable) = receiving.body(cap_bytes).await?;
        if let Some(conn) = reusable {
            self.idle.set(Some((origin, conn)));
        }
        Ok((status, location, answer))
    }
}

fn is_redirect(status: u16) -> bool {
    matches!(status, 301 | 302 | 303 | 307 | 308)
}

fn redirects_to_get(status: u16, method: &str) -> bool {
    match status {
        301 | 302 => method == "POST",
        303 => method != "GET" && method != "HEAD",
        _ => false,
    }
}

fn needs_length(method: &str) -> bool {
    matches!(method, "POST" | "PUT" | "PATCH")
}

fn request_head(
    method: &str,
    url: &Url,
    headers: &[(&str, &[u8])],
    body: &[u8],
) -> Result<Vec<u8>, String> {
    let length = body.len().to_string();
    let mut fields: Vec<(&str, &[u8])> = Vec::with_capacity(headers.len() + 2);
    fields.push(("host", url.authority().as_bytes()));
    fields.extend_from_slice(headers);
    if !body.is_empty() || needs_length(method) {
        fields.push(("content-length", length.as_bytes()));
    }
    let mut out = Vec::with_capacity(READ_BYTES);
    http1::write_request_head(&mut out, method, url.path_and_query(), &fields)
        .map_err(|e| format!("invalid request: {e:?}"))?;
    Ok(out)
}

fn connect_message(error: &NetError) -> String {
    match error {
        NetError::Refused => "connection refused".to_owned(),
        NetError::Timeout => "connection timed out".to_owned(),
        other => format!("cannot connect: {other}"),
    }
}

fn io_message(error: &NetError) -> String {
    match error {
        NetError::Reset => "connection reset".to_owned(),
        NetError::Timeout => "the connection timed out".to_owned(),
        NetError::Io(std::io::ErrorKind::InvalidData) => {
            "the peer broke the TLS protocol".to_owned()
        }
        other => other.to_string(),
    }
}

struct Inbox {
    bytes: Vec<u8>,
    start: usize,
    end: usize,
}

impl Inbox {
    fn new() -> Inbox {
        Inbox {
            bytes: vec![0; READ_BYTES],
            start: 0,
            end: 0,
        }
    }

    fn is_empty(&self) -> bool {
        self.start == self.end
    }

    fn held(&self) -> &[u8] {
        self.bytes.get(self.start..self.end).unwrap_or_default()
    }

    fn consume(&mut self, used_bytes: usize) {
        assert!(
            used_bytes <= self.end - self.start,
            "a reader uses held bytes"
        );
        self.start += used_bytes;
        if self.start == self.end {
            self.start = 0;
            self.end = 0;
        }
    }

    fn fill(&mut self, read_bytes: usize) {
        assert!(
            read_bytes <= self.bytes.len() - self.end,
            "a read fills its room"
        );
        self.end += read_bytes;
    }

    fn room(&mut self) -> &mut [u8] {
        if self.end == self.bytes.len() && self.start > 0 {
            self.bytes.copy_within(self.start..self.end, 0);
            self.end -= self.start;
            self.start = 0;
        }
        if self.end == self.bytes.len() && self.bytes.len() < INBOX_BYTES_MAX {
            let grown = (self.bytes.len() + READ_BYTES).min(INBOX_BYTES_MAX);
            self.bytes.resize(grown, 0);
        }
        self.bytes.get_mut(self.end..).unwrap_or_default()
    }
}

struct Conn {
    stream: Box<dyn ByteStream>,
    inbox: Inbox,
}

struct Sent {
    conn: Conn,
}

struct Receiving {
    conn: Conn,
    body: http1::Body,
}

async fn resolve_and_connect(
    net: &Arc<dyn Net>,
    origin: &Origin,
) -> Result<Box<dyn ByteStream>, String> {
    let failed = |message: String| format!("connect to {}: {message}", origin.host);
    let addresses: Vec<SocketAddr> = net
        .resolve(&origin.host, origin.port)
        .await
        .map_err(|e| failed(format!("cannot resolve the destination: {e}")))?;
    let mut failure = failed("the name resolved to no address".to_owned());
    for address in addresses {
        match net.connect(address).await {
            Ok(stream) => return Ok(stream),
            Err(error) => failure = failed(connect_message(&error)),
        }
    }
    Err(failure)
}

impl Conn {
    async fn open(http: &Http, origin: &Origin) -> Result<Conn, String> {
        let stream = resolve_and_connect(&http.net, origin).await?;
        if !origin.https {
            return Ok(Conn::over(stream));
        }
        let config = http.tls()?;
        let tls = tls_stream::connect(&config, &origin.host, stream, &http.net)
            .await
            .map_err(|e| format!("TLS with {}: {e}", origin.host))?;
        Ok(Conn::over(Box::new(tls)))
    }

    fn over(stream: Box<dyn ByteStream>) -> Conn {
        Conn {
            stream,
            inbox: Inbox::new(),
        }
    }

    fn is_open(&mut self) -> bool {
        let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
        let mut probe = [0_u8; 1];
        matches!(
            self.stream.poll_read(&mut cx, &mut probe),
            std::task::Poll::Pending
        )
    }

    async fn write_all(&mut self, mut bytes: &[u8]) -> Result<(), String> {
        // Bound: each turn writes at least one byte of `bytes`.
        while !bytes.is_empty() {
            let written = poll_fn(|cx| self.stream.poll_write(cx, bytes))
                .await
                .map_err(|e| format!("HTTP request: {}", io_message(&e)))?;
            if written == 0 {
                return Err("HTTP request: connection closed".to_owned());
            }
            bytes = bytes.get(written..).unwrap_or_default();
        }
        Ok(())
    }

    async fn read_more(&mut self) -> Result<usize, NetError> {
        let read = poll_fn(|cx| {
            let room = self.inbox.room();
            self.stream.poll_read(cx, room)
        })
        .await?;
        self.inbox.fill(read);
        Ok(read)
    }

    async fn send(mut self, head: &[u8], body: &[u8]) -> Result<Sent, String> {
        if head.len() + body.len() <= READ_BYTES {
            let mut whole = Vec::with_capacity(head.len() + body.len());
            whole.extend_from_slice(head);
            whole.extend_from_slice(body);
            self.write_all(&whole).await?;
        } else {
            self.write_all(head).await?;
            self.write_all(body).await?;
        }
        Ok(Sent { conn: self })
    }
}

fn location(head: &http1::ResponseHead) -> Option<Vec<u8>> {
    head.values("location").next().map(<[u8]>::to_vec)
}

impl Sent {
    async fn head(mut self, method: &str) -> Result<(u16, Option<Vec<u8>>, Receiving), String> {
        let mut reader = http1::AwaitingHead::for_method(method);
        let mut interim: u32 = 0;
        // Bound: the head is at most HEAD_BYTES_MAX, and at most INTERIM_MAX interim heads come first.
        loop {
            let read = reader
                .read(self.conn.inbox.held())
                .map_err(|e| format!("HTTP request: invalid response head: {e:?}"))?;
            match read {
                http1::HeadRead::More(same) => {
                    reader = same;
                    let read = self
                        .conn
                        .read_more()
                        .await
                        .map_err(|e| format!("HTTP request: {}", io_message(&e)))?;
                    if read == 0 {
                        return Err(
                            "HTTP request: connection closed before the response head".to_owned()
                        );
                    }
                }
                http1::HeadRead::Interim { next, used_bytes } => {
                    interim += 1;
                    if interim > INTERIM_MAX {
                        return Err("HTTP request: too many interim responses".to_owned());
                    }
                    self.conn.inbox.consume(used_bytes);
                    reader = next;
                }
                http1::HeadRead::Final {
                    head,
                    body,
                    used_bytes,
                } => {
                    self.conn.inbox.consume(used_bytes);
                    let receiving = Receiving {
                        conn: self.conn,
                        body,
                    };
                    return Ok((head.status, location(&head), receiving));
                }
            }
        }
    }
}

impl Receiving {
    async fn body(mut self, cap_bytes: usize) -> Result<(Vec<u8>, Option<Conn>), String> {
        let failed = |message: &str| format!("read the response: {message}");
        let mut data = Vec::new();
        // Bound: each turn takes the bytes of one read, and the body's framing or the peer's close ends it; `cap_bytes` bounds the data.
        loop {
            let reader = match self.body {
                http1::Body::Done(end) => {
                    let reusable =
                        (end.keep_alive && self.conn.inbox.is_empty()).then_some(self.conn);
                    return Ok((data, reusable));
                }
                http1::Body::More(reader) => reader,
            };
            let (next, used) = reader
                .read(self.conn.inbox.held(), &mut data)
                .map_err(|e| failed(body_message(e)))?;
            self.conn.inbox.consume(used);
            if data.len() > cap_bytes {
                return Err(failed("length limit exceeded"));
            }
            self.body = next;
            let http1::Body::More(reader) = &self.body else {
                continue;
            };
            let read = self
                .conn
                .read_more()
                .await
                .map_err(|e| failed(&io_message(&e)))?;
            if read == 0 {
                let _ = reader
                    .clone()
                    .close()
                    .map_err(|e| failed(body_message(e)))?;
                self.body = http1::Body::Done(http1::BodyEnd { keep_alive: false });
            }
        }
    }
}

fn body_message(error: http1::BodyError) -> &'static str {
    match error {
        http1::BodyError::Truncated => "connection closed before the body ended",
        http1::BodyError::Chunked(_) => "invalid chunked body",
    }
}
