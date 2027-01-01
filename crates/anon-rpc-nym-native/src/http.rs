use std::fmt;
use std::future::poll_fn;

use http1::{AwaitingHead, Body, DECODED_PER_WIRE_MAX, Gunzip, HeadRead};
use poll_loop::{ByteStream, NetError};

use crate::bounds::HTTP_READ_BYTES;

#[derive(Debug)]
pub(crate) enum Broken {
    Net(NetError),
    Closed,
    Malformed,
    TooLong,
}

impl fmt::Display for Broken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Broken::Net(error) => write!(f, "connection failed: {error}"),
            Broken::Closed => f.write_str("closed the connection"),
            Broken::Malformed => f.write_str("sent a malformed response"),
            Broken::TooLong => f.write_str("sent a response past its bound"),
        }
    }
}

pub(crate) struct Request<'a> {
    pub(crate) method: &'a str,
    pub(crate) path: &'a str,
    pub(crate) headers: &'a [(&'a str, &'a [u8])],
    pub(crate) body: &'a [u8],
}

pub(crate) struct Answered {
    pub(crate) status: u16,
    pub(crate) body: Vec<u8>,
    pub(crate) keep_alive: bool,
}

pub(crate) async fn exchange(
    stream: &mut dyn ByteStream,
    request: &Request<'_>,
    body_max: usize,
) -> Result<Answered, Broken> {
    let mut bytes = Vec::new();
    http1::write_request_head(&mut bytes, request.method, request.path, request.headers)
        .map_err(|_| Broken::Malformed)?;
    bytes.extend_from_slice(request.body);
    write_all(stream, &bytes).await?;
    let mut held = Vec::new();
    let (status, gzip, body) = read_head(stream, request.method, &mut held).await?;
    let mut answered = read_body(stream, status, body, held, body_max).await?;
    if gzip && !sim_canary!("directory-page-stays-compressed") {
        answered.body = gunzip(&answered.body, body_max)?;
    }
    Ok(answered)
}

fn gunzip(mut encoded: &[u8], body_max: usize) -> Result<Vec<u8>, Broken> {
    let unbounded = sim_canary!("directory-page-unbounded");
    let mut gunzip = Gunzip::new(if unbounded {
        u64::MAX
    } else {
        DECODED_PER_WIRE_MAX
    });
    let mut out = Vec::new();
    // Bound: each turn takes input or writes output, up to `body_max` of it.
    loop {
        let before = (encoded.len(), out.len());
        let decoded = gunzip.decode(&mut encoded, &mut out);
        decoded.map_err(|_| Broken::Malformed)?;
        if out.len() > body_max && !unbounded {
            return Err(Broken::TooLong);
        }
        if before == (encoded.len(), out.len()) {
            break;
        }
    }
    gunzip.finish().map_err(|_| Broken::Malformed)?;
    Ok(out)
}

async fn write_all(stream: &mut dyn ByteStream, mut bytes: &[u8]) -> Result<(), Broken> {
    // Bound: each turn writes at least one byte of the request.
    while !bytes.is_empty() {
        let wrote = poll_fn(|cx| stream.poll_write(cx, bytes)).await;
        let wrote = wrote.map_err(Broken::Net)?;
        if wrote == 0 {
            return Err(Broken::Closed);
        }
        bytes = bytes.get(wrote..).unwrap_or_default();
    }
    Ok(())
}

async fn read_head(
    stream: &mut dyn ByteStream,
    method: &str,
    bytes: &mut Vec<u8>,
) -> Result<(u16, bool, Body), Broken> {
    let mut parser = AwaitingHead::for_method(method);
    // Bound: each turn reads at least one byte or uses a bytes head, and the parser bounds the head.
    loop {
        match parser.read(bytes).map_err(|_| Broken::Malformed)? {
            HeadRead::More(next) => {
                parser = next;
                read_more(stream, bytes).await?;
            }
            HeadRead::Interim { next, used_bytes } => {
                parser = next;
                bytes.drain(..used_bytes);
            }
            HeadRead::Final {
                head,
                body,
                used_bytes,
            } => {
                bytes.drain(..used_bytes);
                let codings = head.headers();
                let codings =
                    codings.filter(|(name, _)| name.eq_ignore_ascii_case("content-encoding"));
                let gzip = http1::is_gzip(codings.map(|(_, value)| value));
                return Ok((head.status, gzip, body));
            }
        }
    }
}

async fn read_body(
    stream: &mut dyn ByteStream,
    status: u16,
    mut body: Body,
    mut held: Vec<u8>,
    body_max: usize,
) -> Result<Answered, Broken> {
    let mut out = Vec::new();
    // Bound: each turn reads at least one byte, up to `body_max` of them.
    loop {
        let reader = match body {
            Body::Done(end) => {
                return Ok(Answered {
                    status,
                    body: out,
                    keep_alive: end.keep_alive && held.is_empty(),
                });
            }
            Body::More(reader) => reader,
        };
        if held.is_empty() {
            read_more(stream, &mut held).await?;
        }
        let read = reader.read(&held, &mut out);
        let (next, used) = read.map_err(|_| Broken::Malformed)?;
        if out.len() > body_max {
            return Err(Broken::TooLong);
        }
        held.drain(..used);
        body = next;
    }
}

async fn read_more(stream: &mut dyn ByteStream, held: &mut Vec<u8>) -> Result<(), Broken> {
    let at = held.len();
    held.resize(at + HTTP_READ_BYTES, 0);
    let read = poll_fn(|cx| stream.poll_read(cx, held.get_mut(at..).unwrap_or_default())).await;
    let read = read.map_err(Broken::Net)?;
    held.truncate(at + read);
    if read == 0 {
        return Err(Broken::Closed);
    }
    Ok(())
}
