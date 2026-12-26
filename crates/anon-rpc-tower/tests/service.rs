use std::future::{Future, poll_fn};
use std::io::{Read as _, Write as _};
use std::net::TcpListener;
use std::pin::pin;
use std::sync::{Arc, mpsc};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use anon_rpc::AnonRpcWorker;
use anon_rpc_tower::{AnonRpcService, ResponseUrl};
use http_body_util::{BodyExt as _, Full, StreamBody};
use tower_service::Service as _;

const REPLY: &[u8] = b"HTTP/1.1 200 OK\r\ncontent-type: text/plain\r\ncontent-length: 2\r\n\r\nok";

struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

fn block_on<F: Future>(future: F) -> F::Output {
    let waker = Waker::from(Arc::new(Unpark(thread::current())));
    let mut context = Context::from_waker(&waker);
    let mut future = pin!(future);
    // Bound: each pass polls the future once; it ends when the future completes.
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
        thread::park();
    }
}

fn server() -> (u16, mpsc::Receiver<String>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let (seen, heads) = mpsc::channel();
    thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut request = Vec::new();
        let mut buffer = [0; 4096];
        while !complete(&request) {
            let read = stream.read(&mut buffer).unwrap();
            assert_ne!(read, 0, "the client closed before its request ended");
            request.extend_from_slice(&buffer[..read]);
        }
        seen.send(String::from_utf8(request).unwrap()).unwrap();
        stream.write_all(REPLY).unwrap();
    });
    (port, heads)
}

fn complete(request: &[u8]) -> bool {
    let text = String::from_utf8_lossy(request);
    let Some((head, body)) = text.split_once("\r\n\r\n") else {
        return false;
    };
    if head.contains("transfer-encoding: chunked") {
        return body.ends_with("0\r\n\r\n");
    }
    let length = head
        .lines()
        .find_map(|line| line.strip_prefix("content-length: "))
        .map_or(0, |length| length.parse().unwrap());
    body.len() >= length
}

async fn call<B>(request: http::Request<B>) -> http::Response<Vec<u8>>
where
    B: http_body::Body + Send + 'static,
    B::Data: Send,
{
    let mut service = AnonRpcService::new(AnonRpcWorker::direct_for_tests());
    poll_fn(|cx| tower_service::Service::<http::Request<B>>::poll_ready(&mut service, cx))
        .await
        .unwrap();
    let response = service.call(request).await.unwrap();
    let (parts, body) = response.into_parts();
    let body = body.collect().await.unwrap().to_bytes().to_vec();
    http::Response::from_parts(parts, body)
}

#[test]
fn serves_fetch_as_a_tower_service() {
    let (port, heads) = server();
    let url = format!("http://127.0.0.1:{port}/path");
    let request = http::Request::post(&url)
        .header("x-test", "1")
        .body(Full::new(bytes::Bytes::from_static(b"abc")))
        .unwrap();
    let response = block_on(call(request));
    let head = heads.recv().unwrap();
    assert!(head.starts_with("POST /path HTTP/1.1\r\n"), "{head}");
    assert!(head.contains("x-test: 1\r\n"), "{head}");
    assert!(head.contains("content-length: 3\r\n"), "{head}");
    assert!(head.ends_with("\r\n\r\nabc"), "{head}");
    assert_eq!(response.status(), 200);
    assert_eq!(response.headers()["content-type"], "text/plain");
    assert_eq!(response.body(), b"ok");
    assert_eq!(response.extensions().get(), Some(&ResponseUrl(url)));
}

#[test]
fn sends_a_streamed_body_chunked() {
    let (port, heads) = server();
    let frames = [b"ab".as_slice(), b"cd".as_slice()]
        .map(|chunk| Ok::<_, std::convert::Infallible>(http_body::Frame::data(chunk)));
    let body = StreamBody::new(Pending::new(frames));
    let request = http::Request::put(format!("http://127.0.0.1:{port}/"))
        .body(body)
        .unwrap();
    let response = block_on(call(request));
    let head = heads.recv().unwrap();
    assert!(head.contains("transfer-encoding: chunked\r\n"), "{head}");
    assert!(
        head.ends_with("\r\n\r\n2\r\nab\r\n2\r\ncd\r\n0\r\n\r\n"),
        "{head}"
    );
    assert_eq!(response.body(), b"ok");
}

struct Pending<T> {
    items: std::collections::VecDeque<T>,
}

impl<T> Pending<T> {
    fn new(items: impl IntoIterator<Item = T>) -> Self {
        Pending {
            items: items.into_iter().collect(),
        }
    }
}

impl<T: Unpin> futures_core::Stream for Pending<T> {
    type Item = T;

    fn poll_next(mut self: std::pin::Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Option<T>> {
        Poll::Ready(self.items.pop_front())
    }
}
