use std::{sync::Arc, time::Duration};

use bytes::Bytes;
use futures_util::{FutureExt as _, StreamExt as _, future::BoxFuture, stream::BoxStream};
use http::StatusCode;
use http_body_util::BodyExt as _;
use rustls::{HandshakeKind, pki_types::PrivateKeyDer};
use tokio::{
    io::{AsyncReadExt as _, AsyncWriteExt as _, DuplexStream},
    net::TcpListener,
    sync::{Mutex, mpsc, oneshot},
    time::timeout,
};

use super::{Fake, get, read_text, serve, streaming, text};
use crate::{
    ErrorCode,
    tor::{Io, SharedClient, Tor, TorError},
};

const PROMPTLY: Duration = Duration::from_secs(5);

#[tokio::test]
async fn delivers_a_streamed_response_before_its_end_is_sent() {
    let (chunks, receiver) = mpsc::channel(1);
    let receiver = Arc::new(Mutex::new(Some(receiver)));
    let server = serve(move |_| {
        let receiver = receiver.clone();
        async move { streaming(receiver.lock().await.take().unwrap()) }
    })
    .await;
    let worker = Fake::ready().worker();

    let response = worker.fetch(get(&server.url("/"))).await.unwrap();
    let mut body = response.into_body();
    chunks.send(Bytes::from("first")).await.unwrap();
    let frame = timeout(PROMPTLY, body.frame())
        .await
        .unwrap()
        .unwrap()
        .unwrap();
    assert_eq!(frame.into_data().unwrap(), "first");

    chunks.send(Bytes::from("rest")).await.unwrap();
    drop(chunks);
    let rest = body.collect().await.unwrap().to_bytes();
    assert_eq!(rest, "rest");
}

/// A raw server that reports when a request arrives and when the client
/// then closes the connection.
async fn hanging_server() -> (u16, oneshot::Receiver<()>, oneshot::Receiver<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    let (received, on_received) = oneshot::channel();
    let (ended, on_ended) = oneshot::channel();
    tokio::spawn(async move {
        let (mut stream, _) = listener.accept().await.unwrap();
        let mut request = Vec::new();
        let mut buf = [0; 1024];
        while !request.windows(4).any(|w| w == b"\r\n\r\n") {
            let n = stream.read(&mut buf).await.unwrap();
            request.extend_from_slice(&buf[..n]);
        }
        received.send(()).unwrap();
        while stream.read(&mut buf).await.is_ok_and(|n| n > 0) {}
        let _ = ended.send(());
    });
    (port, on_received, on_ended)
}

#[tokio::test]
async fn dropping_the_fetch_future_ends_the_transfer() {
    let (port, received, ended) = hanging_server().await;
    let worker = Fake::ready().worker();

    let fetch = tokio::spawn({
        let worker = worker.clone();
        async move {
            worker
                .fetch(get(&format!("http://localhost:{port}/")))
                .await
        }
    });
    received.await.unwrap();
    fetch.abort();

    timeout(PROMPTLY, ended).await.unwrap().unwrap();
    drop(worker);
}

#[tokio::test]
async fn dropping_the_response_body_ends_the_transfer() {
    let (ended, on_ended) = mpsc::channel(1);
    let server = serve(move |_| {
        let ended = ended.clone();
        async move {
            let (chunks, receiver) = mpsc::channel(1);
            tokio::spawn(async move {
                while chunks.send(Bytes::from("chunk")).await.is_ok() {
                    tokio::time::sleep(Duration::from_millis(10)).await;
                }
                ended.send(()).await.unwrap();
            });
            streaming(receiver)
        }
    })
    .await;
    let worker = Fake::ready().worker();
    let mut on_ended = on_ended;

    let response = worker.fetch(get(&server.url("/"))).await.unwrap();
    let mut body = response.into_body();
    body.frame().await.unwrap().unwrap();
    drop(body);

    timeout(PROMPTLY, on_ended.recv()).await.unwrap().unwrap();
    drop(worker);
}

#[tokio::test]
async fn rejects_userinfo_and_other_schemes() {
    let worker = Fake::ready().worker();
    for url in ["http://user:pass@localhost:1/", "ftp://localhost/"] {
        let error = worker.fetch(get(url)).await.unwrap_err();
        assert_eq!(error.code(), ErrorCode::Unsupported, "{url}");
    }
}

#[tokio::test]
async fn rejects_a_certificate_outside_the_webpki_roots() {
    let certified = rcgen::generate_simple_self_signed(vec!["localhost".to_owned()]).unwrap();
    let config = rustls::ServerConfig::builder_with_provider(Arc::new(
        rustls::crypto::ring::default_provider(),
    ))
    .with_safe_default_protocol_versions()
    .unwrap()
    .with_no_client_auth()
    .with_single_cert(
        vec![certified.cert.der().clone()],
        PrivateKeyDer::from(certified.signing_key),
    )
    .unwrap();
    let acceptor = tokio_rustls::TlsAcceptor::from(Arc::new(config));
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    tokio::spawn(async move {
        let (stream, _) = listener.accept().await.unwrap();
        if let Ok(mut tls) = acceptor.accept(stream).await {
            let _ = tls
                .write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n")
                .await;
        }
    });
    let worker = Fake::ready().worker();

    let error = worker
        .fetch(get(&format!("https://localhost:{port}/")))
        .await
        .unwrap_err();

    assert_eq!(error.code(), ErrorCode::ProtocolError, "{error}");
}

#[tokio::test]
async fn resumes_tls_sessions_within_a_worker_and_key_and_never_across_them() {
    let certified = rcgen::generate_simple_self_signed(vec!["localhost".to_owned()]).unwrap();
    let mut roots = rustls::RootCertStore::empty();
    roots.add(certified.cert.der().clone()).unwrap();
    let ring = Arc::new(rustls::crypto::ring::default_provider());
    let trusting = rustls::ClientConfig::builder_with_provider(ring.clone())
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth();
    let config = rustls::ServerConfig::builder_with_provider(ring)
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(
            vec![certified.cert.der().clone()],
            PrivateKeyDer::from(certified.signing_key),
        )
        .unwrap();
    let acceptor = tokio_rustls::TlsAcceptor::from(Arc::new(config));
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    let (handshakes, mut kinds) = mpsc::unbounded_channel();
    tokio::spawn(async move {
        loop {
            let (stream, _) = listener.accept().await.unwrap();
            let mut tls = acceptor.accept(stream).await.unwrap();
            handshakes
                .send(tls.get_ref().1.handshake_kind().unwrap())
                .unwrap();
            let mut head = Vec::new();
            while !head.ends_with(b"\r\n\r\n") {
                head.push(tls.read_u8().await.unwrap());
            }
            // Closing makes the next request open a new connection.
            tls.write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\nconnection: close\r\n\r\nok")
                .await
                .unwrap();
            tls.shutdown().await.unwrap();
        }
    });
    let fake = Fake::ready();
    let first = fake.worker_with_tls(&trusting);
    let second = fake.worker_with_tls(&trusting);
    let url = format!("https://localhost:{port}/");

    let mut seen = Vec::new();
    for (worker, key) in [
        (&first, None),
        (&first, None),
        (&second, None),
        (&first, Some("a")),
        (&first, Some("a")),
        (&first, Some("b")),
        (&first, None),
    ] {
        let mut request = get(&url);
        if let Some(key) = key {
            request.extensions_mut().insert(anon_options(key));
        }
        let response = worker.fetch(request).await.unwrap();
        assert_eq!(read_text(response).await, "ok");
        seen.push(kinds.recv().await.unwrap());
    }

    use HandshakeKind::{Full, Resumed};
    assert_eq!(seen, [Full, Resumed, Full, Full, Resumed, Full, Resumed]);
}

#[tokio::test]
async fn reuses_connections_within_a_worker_and_never_across_workers() {
    let server = serve(|_| async { text(StatusCode::OK, "ok") }).await;
    let fake = Fake::ready();
    let first = fake.worker();
    let second = fake.worker();
    let fetch = |worker: &crate::AnonRpcWorker| {
        let request = get(&server.url("/"));
        let worker = worker.clone();
        async move {
            let response = worker.fetch(request).await.unwrap();
            assert_eq!(read_text(response).await, "ok");
            // The connection returns to the pool in the background.
            tokio::time::sleep(Duration::from_millis(50)).await;
        }
    };

    fetch(&first).await;
    fetch(&first).await;
    assert_eq!(server.connections(), 1);

    fetch(&second).await;
    assert_eq!(server.connections(), 2);
    fetch(&first).await;
    fetch(&second).await;
    assert_eq!(server.connections(), 2);
}

/// The body of one request on `stream`, after its head.
async fn request_body(stream: &mut (impl tokio::io::AsyncRead + Unpin)) -> String {
    let mut head = Vec::new();
    while !head.ends_with(b"\r\n\r\n") {
        head.push(stream.read_u8().await.unwrap());
    }
    let head = String::from_utf8(head).unwrap().to_ascii_lowercase();
    let length = head
        .lines()
        .find_map(|line| line.strip_prefix("content-length: "))
        .map_or(0, |n| n.trim().parse().unwrap());
    let mut body = vec![0; length];
    stream.read_exact(&mut body).await.unwrap();
    String::from_utf8(body).unwrap()
}

fn post(url: &str, body: &'static str) -> http::Request<crate::Body> {
    http::Request::post(url)
        .body(crate::Body::from(body))
        .unwrap()
}

#[tokio::test]
async fn fails_a_written_request_whose_connection_closes_with_network_error() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    let (bodies, mut received) = mpsc::unbounded_channel();
    tokio::spawn(async move {
        // The connection answers one request, then closes once the second
        // has arrived, as a server's idle timeout can.
        let (mut stream, _) = listener.accept().await.unwrap();
        bodies.send(request_body(&mut stream).await).unwrap();
        stream
            .write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 5\r\n\r\nfirst")
            .await
            .unwrap();
        bodies.send(request_body(&mut stream).await).unwrap();
        drop(stream);
        while let Ok((mut stream, _)) = listener.accept().await {
            bodies.send(request_body(&mut stream).await).unwrap();
        }
    });
    let worker = Fake::ready().worker();
    let url = format!("http://localhost:{port}/");

    let response = worker.fetch(post(&url, "a")).await.unwrap();
    assert_eq!(read_text(response).await, "first");
    // The connection returns to the pool in the background.
    tokio::time::sleep(Duration::from_millis(50)).await;
    let error = worker.fetch(post(&url, "b")).await.unwrap_err();

    assert_eq!(error.code(), ErrorCode::NetworkError);
    tokio::time::sleep(Duration::from_millis(50)).await;
    let mut seen = Vec::new();
    while let Ok(body) = received.try_recv() {
        seen.push(body);
    }
    assert_eq!(seen, ["a", "b"]);
}

/// A Tor client whose streams are in-memory pipes, each of whose server
/// ends it hands to the test.
struct PipeTor(mpsc::UnboundedSender<DuplexStream>);

impl Tor for PipeTor {
    fn isolated(&self) -> Arc<dyn Tor> {
        Arc::new(PipeTor(self.0.clone()))
    }

    fn bootstrap(&self) -> BoxFuture<'_, Result<(), TorError>> {
        async { Ok(()) }.boxed()
    }

    fn bootstrap_events(&self) -> BoxStream<'static, Result<String, TorError>> {
        futures_util::stream::empty().boxed()
    }

    fn connect(&self, _host: String, _port: u16) -> BoxFuture<'_, Result<Box<dyn Io>, TorError>> {
        let (client, server) = tokio::io::duplex(64 * 1024);
        self.0.send(server).unwrap();
        async move { Ok(Box::new(client) as Box<dyn Io>) }.boxed()
    }
}

#[tokio::test]
async fn resends_a_request_its_pooled_connection_hands_back_unsent_once_on_a_new_connection() {
    let (streams, mut accepted) = mpsc::unbounded_channel();
    let tor = PipeTor(streams);
    let worker = crate::AnonRpcWorker::start(
        async move { Ok(SharedClient::new(Arc::new(tor))) },
        crate::fetch::worker_tls(&crate::fetch::TLS),
    );
    let url = "http://rpc.example/";

    let (response, mut first) = tokio::join!(worker.fetch(post(url, "a")), async {
        let mut stream = accepted.recv().await.unwrap();
        assert_eq!(request_body(&mut stream).await, "a");
        stream
            .write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 5\r\n\r\nfirst")
            .await
            .unwrap();
        stream
    });
    assert_eq!(read_text(response.unwrap()).await, "first");
    // The connection returns to the pool in the background.
    tokio::time::sleep(Duration::from_millis(50)).await;

    // The server closes the idle connection. Its client task has not run
    // since, so the pool still holds the connection as ready, and hyper hands
    // the request back once the task finds the connection closed.
    first.shutdown().await.unwrap();
    drop(first);
    let resent = async {
        let mut stream = accepted.recv().await.unwrap();
        assert_eq!(request_body(&mut stream).await, "b");
        stream
            .write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 6\r\n\r\nsecond")
            .await
            .unwrap();
        // Hold the connection open while the response is read.
        tokio::spawn(async move {
            let _stream = stream;
            std::future::pending::<()>().await;
        });
    };
    let (response, resent) = tokio::join!(worker.fetch(post(url, "b")), timeout(PROMPTLY, resent));
    resent.expect("the request goes out on a new connection");

    assert_eq!(read_text(response.unwrap()).await, "second");
    assert!(accepted.try_recv().is_err());
}

#[tokio::test]
async fn drops_a_connection_idle_for_15_seconds() {
    let server = serve(|_| async { text(StatusCode::OK, "ok") }).await;
    let worker = Fake::ready().worker();
    let fetch = || async {
        let response = worker.fetch(get(&server.url("/"))).await.unwrap();
        assert_eq!(read_text(response).await, "ok");
        // The connection returns to the pool in the background.
        tokio::time::sleep(Duration::from_millis(50)).await;
    };

    fetch().await;
    tokio::time::pause();
    tokio::time::advance(Duration::from_secs(14)).await;
    tokio::time::resume();
    fetch().await;
    assert_eq!(server.connections(), 1);

    tokio::time::pause();
    tokio::time::advance(Duration::from_secs(15)).await;
    tokio::time::resume();
    fetch().await;
    assert_eq!(server.connections(), 2);
}

#[tokio::test]
async fn serves_fetch_as_a_tower_service() {
    use tower_service::Service as _;

    let server = serve(|_| async { text(StatusCode::OK, "ok") }).await;
    let mut service = Fake::ready().worker();

    std::future::poll_fn(|cx| service.poll_ready(cx))
        .await
        .unwrap();
    let response = service.call(get(&server.url("/"))).await.unwrap();

    assert_eq!(read_text(response).await, "ok");
}

#[tokio::test]
async fn opens_a_connection_once_when_its_stream_fails() {
    let server = serve(|_| async { text(StatusCode::OK, "ok") }).await;
    let fake = Fake::ready();
    let worker = fake.worker();
    worker.ready().await.unwrap();
    let isolations = fake.isolations();

    fake.reset(1);
    let error = worker.fetch(get(&server.url("/"))).await.unwrap_err();

    assert_eq!(error.code(), ErrorCode::NetworkError);
    assert_eq!(server.connections(), 0);
    assert_eq!(fake.isolations(), isolations);
    let response = worker.fetch(get(&server.url("/"))).await.unwrap();
    assert_eq!(read_text(response).await, "ok");
}

#[tokio::test]
async fn an_isolation_key_takes_circuits_and_connections_of_its_own() {
    let server = serve(|_| async { text(StatusCode::OK, "ok") }).await;
    let fake = Fake::ready();
    let worker = fake.worker();
    worker.ready().await.unwrap();
    let isolations = fake.isolations();
    let keyed = |key: &str| {
        let mut request = get(&server.url("/"));
        request.extensions_mut().insert(anon_options(key));
        request
    };
    let call = |request| async {
        let response = worker.fetch(request).await.unwrap();
        assert_eq!(read_text(response).await, "ok");
        // The connection returns to the pool in the background.
        tokio::time::sleep(Duration::from_millis(50)).await;
    };

    call(keyed("a")).await;
    call(keyed("a")).await;
    assert_eq!(server.connections(), 1);
    assert_eq!(fake.isolations(), isolations + 1);
    call(keyed("b")).await;
    assert_eq!(server.connections(), 2);
    assert_eq!(fake.isolations(), isolations + 2);
    call(get(&server.url("/"))).await;
    assert_eq!(server.connections(), 3);
    assert_eq!(fake.isolations(), isolations + 2);
}

/// Forwarded entries holding `anonOptions.isolationKey` (§9.3).
fn anon_options(key: &str) -> crate::RequestFields {
    crate::RequestFields(vec![(
        "anonOptions".into(),
        crate::Value::Map(vec![(
            "isolationKey".into(),
            crate::Value::String(key.into()),
        )]),
    )])
}

#[tokio::test]
async fn refuses_an_isolation_key_that_is_not_a_short_string() {
    use crate::Value;
    let fake = Fake::ready();
    let worker = fake.worker();
    let options = |key| Value::Map(vec![("isolationKey".into(), key)]);
    for fields in [
        vec![("anonOptions".into(), options(Value::String(String::new())))],
        vec![(
            "anonOptions".into(),
            options(Value::String("k".repeat(257))),
        )],
        vec![("anonOptions".into(), options(Value::Number(1.0)))],
        vec![("anonOptions".into(), Value::String("account-1".into()))],
        // Where spec 0.3.5 placed it: refused rather than left unread.
        vec![("isolationKey".into(), Value::String("account-1".into()))],
    ] {
        let mut request = get("http://a.invalid/");
        request
            .extensions_mut()
            .insert(crate::RequestFields(fields));
        let error = worker.fetch(request).await.unwrap_err();
        assert_eq!(error.code(), ErrorCode::Unsupported);
    }
}
