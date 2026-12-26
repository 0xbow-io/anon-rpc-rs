use std::future::Future;
use std::io;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};

use bytes::Bytes;
use http::Request;
use http_body_util::{BodyExt, Empty};

const HEAD: &[u8] = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n";
const POLLS_MAX: u32 = 100_000;

struct Wire {
    response: Vec<u8>,
    at: usize,
    written: bool,
}

impl hyper::rt::Read for Wire {
    fn poll_read(
        mut self: Pin<&mut Self>,
        _: &mut Context<'_>,
        mut buf: hyper::rt::ReadBufCursor<'_>,
    ) -> Poll<io::Result<()>> {
        if !self.written {
            return Poll::Pending;
        }
        let end = self.response.len().min(self.at + buf.remaining());
        let at = self.at;
        buf.put_slice(&self.response[at..end]);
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
        self.written = true;
        Poll::Ready(Ok(buf.len()))
    }

    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

fn drive<T>(
    connection: &mut Pin<&mut impl Future>,
    work: impl Future<Output = T>,
    cx: &mut Context<'_>,
) -> Option<T> {
    let mut work = pin!(work);
    for _ in 0..POLLS_MAX {
        if let Poll::Ready(value) = work.as_mut().poll(cx) {
            return Some(value);
        }
        if connection.as_mut().poll(cx).is_ready() {
            return match work.as_mut().poll(cx) {
                Poll::Ready(value) => Some(value),
                Poll::Pending => None,
            };
        }
    }
    panic!("hyper made no progress on an in-memory wire");
}

pub fn decode(body: &[u8]) -> Option<Vec<u8>> {
    let mut cx = Context::from_waker(Waker::noop());
    let mut response = HEAD.to_vec();
    response.extend_from_slice(body);
    let wire = Wire {
        response,
        at: 0,
        written: false,
    };
    let handshake = pin!(hyper::client::conn::http1::handshake::<_, Empty<Bytes>>(
        wire
    ));
    let Poll::Ready(Ok((mut sender, connection))) = handshake.poll(&mut cx) else {
        panic!("a handshake over a ready wire");
    };
    let mut connection = pin!(connection);
    let request = Request::get("/")
        .header("host", "rpc.example")
        .body(Empty::new())
        .expect("a request");
    let answer = drive(&mut connection, sender.send_request(request), &mut cx)?.ok()?;
    let collected = drive(&mut connection, answer.into_body().collect(), &mut cx)?.ok()?;
    Some(collected.to_bytes().to_vec())
}
