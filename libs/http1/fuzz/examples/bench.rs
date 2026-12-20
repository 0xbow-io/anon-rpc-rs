//! Times http1 beside the incumbent on the work `anon-rpc` gives it. The exchanges run a whole
//! request and response through hyper 1.13's client connection over an in-memory wire that
//! hands out the response in pieces, and through http1's writer and typed reader over the same
//! pieces. The parts compare a JSON-RPC response head with hyper's head path (httparse with 100
//! header slots, then a `HeaderMap` of names and shared value slices), and a chunked body with a
//! loop over httparse's `parse_chunk_size`. Run with `cargo run --release --example bench`.

use std::future::Future;
use std::hint::black_box;
use std::io;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

use bytes::Bytes;
use http::{HeaderMap, HeaderName, HeaderValue, Request};
use http_body_util::{BodyExt, Full};
use http1::{AwaitingHead, Body, HeadRead};

const ROUNDS: u32 = 15;
const HEAD_ITERATIONS: u32 = 200_000;
const BODY_ITERATIONS: u32 = 2_000;
const BODY_BYTES: usize = 64 * 1024;
const CHUNK_BYTES: usize = 4 * 1024;
const EXCHANGE_ITERATIONS: u32 = 2_000;
const PIECE_BYTES: usize = 16 * 1024;
const REQUEST_BODY: &[u8] =
    br#"{"jsonrpc":"2.0","id":1,"method":"eth_getBlockByNumber","params":["latest",false]}"#;

const HEAD: &[u8] = b"HTTP/1.1 200 OK\r\n\
Date: Sat, 19 Dec 2026 12:00:00 GMT\r\n\
Content-Type: application/json\r\n\
Transfer-Encoding: chunked\r\n\
Connection: keep-alive\r\n\
Vary: Accept-Encoding\r\n\
Access-Control-Allow-Origin: *\r\n\
X-Request-Id: 7f3c2a9e-51d4-4c8b-9a77-2e6f0d1b8c45\r\n\
CF-Cache-Status: DYNAMIC\r\n\
Server: cloudflare\r\n\
CF-RAY: 8f1e2d3c4b5a6978-AMS\r\n\
\r\n";

#[expect(
    clippy::disallowed_methods,
    reason = "the benchmark measures wall time"
)]
fn elapsed(iterations: u32, work: &mut impl FnMut()) -> Duration {
    let start = Instant::now();
    for _ in 0..iterations {
        work();
    }
    start.elapsed()
}

/// The fastest of `ROUNDS` rounds for each side, in nanoseconds per operation, with the two
/// sides' rounds interleaved so both see the same load.
fn best_ns_per_op(iterations: u32, mut theirs: impl FnMut(), mut ours: impl FnMut()) -> (f64, f64) {
    let mut best = (Duration::MAX, Duration::MAX);
    for _ in 0..ROUNDS {
        best.0 = best.0.min(elapsed(iterations, &mut theirs));
        best.1 = best.1.min(elapsed(iterations, &mut ours));
    }
    let per_op = |time: Duration| time.as_secs_f64() * 1e9 / f64::from(iterations);
    (per_op(best.0), per_op(best.1))
}

fn hyper_head(buffer: &Bytes) -> (u16, HeaderMap) {
    let mut slots = [httparse::EMPTY_HEADER; 100];
    let mut response = httparse::Response::new(&mut slots);
    let httparse::Status::Complete(_) = response.parse(buffer).expect("a head") else {
        panic!("a whole head");
    };
    let status = response.code.expect("a status");
    let mut headers = HeaderMap::with_capacity(response.headers.len());
    for header in response.headers.iter() {
        let name = HeaderName::from_bytes(header.name.as_bytes()).expect("a name");
        let start = header.value.as_ptr() as usize - buffer.as_ptr() as usize;
        let value = buffer.slice(start..start + header.value.len());
        let value = HeaderValue::from_maybe_shared(value).expect("a value");
        headers.append(name, value);
    }
    (status, headers)
}

fn chunked_body() -> (Vec<u8>, Vec<u8>) {
    let data: Vec<u8> = (0..BODY_BYTES)
        .map(|index| b"0123456789abcdef"[index % 16])
        .collect();
    let mut body = Vec::new();
    for chunk in data.chunks(CHUNK_BYTES) {
        http1::write_chunk(&mut body, chunk);
    }
    http1::write_last_chunk(&mut body);
    (body, data)
}

fn httparse_chunked(body: &[u8], out: &mut Vec<u8>) {
    let mut at = 0;
    loop {
        let httparse::Status::Complete((line, size)) =
            httparse::parse_chunk_size(&body[at..]).expect("a size")
        else {
            panic!("a whole size line");
        };
        at += line;
        let size = usize::try_from(size).expect("a size in memory");
        if size == 0 {
            assert_eq!(&body[at..at + 2], b"\r\n");
            return;
        }
        out.extend_from_slice(&body[at..at + size]);
        at += size;
        assert_eq!(&body[at..at + 2], b"\r\n");
        at += 2;
    }
}

/// An in-memory connection: once a request is written, reads hand out the response in pieces
/// of `PIECE_BYTES`; writes are counted and dropped.
struct Wire {
    response: Bytes,
    at: usize,
    written_bytes: usize,
}

impl hyper::rt::Read for Wire {
    fn poll_read(
        mut self: Pin<&mut Self>,
        _: &mut Context<'_>,
        mut buf: hyper::rt::ReadBufCursor<'_>,
    ) -> Poll<io::Result<()>> {
        if self.written_bytes == 0 {
            return Poll::Pending;
        }
        let end = self
            .response
            .len()
            .min(self.at + buf.remaining().min(PIECE_BYTES));
        buf.put_slice(&self.response[self.at..end]);
        self.at = end;
        Poll::Ready(Ok(()))
    }
}

impl hyper::rt::Write for Wire {
    fn poll_write(
        mut self: Pin<&mut Self>,
        _: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        self.written_bytes += buf.len();
        Poll::Ready(Ok(buf.len()))
    }

    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

/// Polls `work` beside the connection until `work` is ready; the wire never waits.
fn drive<T>(
    connection: &mut Pin<&mut impl Future>,
    work: impl Future<Output = T>,
    cx: &mut Context<'_>,
) -> T {
    let mut work = pin!(work);
    loop {
        if let Poll::Ready(value) = work.as_mut().poll(cx) {
            return value;
        }
        let _ = connection.as_mut().poll(cx);
    }
}

fn hyper_exchange(response: &Bytes) -> Bytes {
    let mut cx = Context::from_waker(Waker::noop());
    let wire = Wire {
        response: response.clone(),
        at: 0,
        written_bytes: 0,
    };
    let handshake = pin!(hyper::client::conn::http1::handshake::<_, Full<Bytes>>(
        wire
    ));
    let Poll::Ready(Ok((mut sender, connection))) = handshake.poll(&mut cx) else {
        panic!("a handshake over a ready wire");
    };
    let mut connection = pin!(connection);
    let request = Request::post("/")
        .header("host", "rpc.example")
        .header("content-type", "application/json")
        .body(Full::new(Bytes::from_static(REQUEST_BODY)))
        .expect("a request");
    let answer = drive(&mut connection, sender.send_request(request), &mut cx);
    let body = answer.expect("a response").into_body();
    let collected = drive(&mut connection, body.collect(), &mut cx);
    collected.expect("a body").to_bytes()
}

fn http1_exchange(
    response: &[u8],
    request: &mut Vec<u8>,
    buffer: &mut Vec<u8>,
    data: &mut Vec<u8>,
) {
    request.clear();
    let length = REQUEST_BODY.len().to_string();
    http1::write_request_head(
        request,
        "POST",
        "/",
        &[
            ("host", b"rpc.example"),
            ("content-type", b"application/json"),
            ("content-length", length.as_bytes()),
        ],
    )
    .expect("a request head");
    request.extend_from_slice(REQUEST_BODY);
    buffer.clear();
    data.clear();
    let mut pieces = response.chunks(PIECE_BYTES);
    let mut reader = AwaitingHead::for_method("POST");
    let mut body = loop {
        buffer.extend_from_slice(pieces.next().expect("a whole head"));
        match reader.read(buffer).expect("a head") {
            HeadRead::More(same) => reader = same,
            HeadRead::Interim { next, used_bytes } => {
                reader = next;
                buffer.drain(..used_bytes);
            }
            HeadRead::Final {
                body, used_bytes, ..
            } => {
                buffer.drain(..used_bytes);
                break body;
            }
        }
    };
    let mut piece: &[u8] = buffer;
    loop {
        let rest = match body {
            Body::Done(_) => return,
            Body::More(rest) => rest,
        };
        let (next, _) = rest.read(piece, data).expect("a body");
        body = next;
        piece = pieces.next().unwrap_or_default();
    }
}

fn exchange(name: &str, response: &[u8], data: &[u8]) {
    let shared = Bytes::copy_from_slice(response);
    assert_eq!(hyper_exchange(&shared), data);
    let (mut request, mut buffer, mut out) = (Vec::new(), Vec::new(), Vec::new());
    http1_exchange(response, &mut request, &mut buffer, &mut out);
    assert_eq!(out, data);
    let (theirs, ours) = best_ns_per_op(
        EXCHANGE_ITERATIONS,
        || {
            black_box(hyper_exchange(black_box(&shared)));
        },
        || {
            http1_exchange(black_box(response), &mut request, &mut buffer, &mut out);
            black_box(&out);
        },
    );
    println!("exchange, {name}, {} response bytes", response.len());
    println!("  hyper          {theirs:>9.1} ns");
    println!("  http1          {ours:>9.1} ns");
}

fn exchanges() {
    let small = br#"{"jsonrpc":"2.0","id":1,"result":"0x13a5f2c"}"#;
    let head = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n",
        small.len()
    );
    exchange(
        "small length body",
        &[head.as_bytes(), small].concat(),
        small,
    );
    let (body, data) = chunked_body();
    let head = &HEAD[..HEAD.len()];
    exchange("chunked body", &[head, &body].concat(), &data);
    let head = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n",
        data.len()
    );
    exchange("length body", &[head.as_bytes(), &data].concat(), &data);
}

fn main() {
    exchanges();
    let buffer = Bytes::from_static(HEAD);
    let (head, used) = http1::parse_head(HEAD)
        .expect("a head")
        .expect("a whole head");
    assert_eq!(used, HEAD.len());
    assert_eq!(hyper_head(&buffer).1.len(), head.headers().len());
    let (theirs, ours) = best_ns_per_op(
        HEAD_ITERATIONS,
        || {
            black_box(hyper_head(black_box(&buffer)));
        },
        || {
            black_box(http1::parse_head(black_box(HEAD)).ok());
        },
    );
    println!(
        "head, {} bytes, {} headers",
        HEAD.len(),
        head.headers().len()
    );
    println!("  hyper's path   {theirs:>9.1} ns");
    println!("  http1          {ours:>9.1} ns");

    let (body, data) = chunked_body();
    let mut out = Vec::new();
    let mut decoder = http1::ChunkedDecoder::new();
    assert_eq!(decoder.decode(&body, &mut out), Ok(body.len()));
    assert_eq!(out, data);
    let mut scratch = Vec::new();
    let (theirs, ours) = best_ns_per_op(
        BODY_ITERATIONS,
        || {
            scratch.clear();
            httparse_chunked(black_box(&body), &mut scratch);
            black_box(&scratch);
        },
        || {
            out.clear();
            let mut decoder = http1::ChunkedDecoder::new();
            black_box(decoder.decode(black_box(&body), &mut out).ok());
        },
    );
    println!(
        "chunked body, {} bytes in {CHUNK_BYTES}-byte chunks",
        body.len()
    );
    println!("  httparse sizes {theirs:>9.1} ns");
    println!("  http1          {ours:>9.1} ns");
}
