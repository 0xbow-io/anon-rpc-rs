use std::{
    io::{Read as _, Write as _},
    sync::{Arc, Mutex},
    time::Duration,
};

use anon_rpc::{AnonRpcWorker, ErrorCode, Request, TlsRoots, Value};
use hyper::{StatusCode, body::Bytes};
use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair, KeyUsagePurpose};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use tokio::{
    io::{AsyncReadExt as _, AsyncWriteExt as _},
    net::TcpListener,
    sync::{Barrier, mpsc, oneshot},
    time::{sleep, timeout},
};

use super::{
    Fake, PROMPTLY, anon_options, get, keyed, ok_server, read_text, serve, streaming, text,
};

const CHECKIN: Duration = Duration::from_millis(50);

#[tokio::test]
async fn delivers_a_streamed_response_before_its_end_is_sent() {
    let (chunks, receiver) = mpsc::channel(1);
    let receiver = Arc::new(Mutex::new(Some(receiver)));
    let server = serve(move |_| {
        let receiver = receiver.lock().unwrap().take();
        async move { streaming(receiver.unwrap()) }
    })
    .await;
    let worker = Fake::ready().worker();

    let response = worker.fetch(get(&server.url("/"))).await.unwrap();
    let mut body = response.into_body();
    chunks.send(Bytes::from("first")).await.unwrap();
    let chunk = timeout(PROMPTLY, body.next_chunk())
        .await
        .unwrap()
        .unwrap()
        .unwrap();
    assert_eq!(chunk, b"first");

    chunks.send(Bytes::from("rest")).await.unwrap();
    drop(chunks);
    assert_eq!(body.bytes().await.unwrap(), b"rest");
}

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
}

#[tokio::test]
async fn dropping_the_response_body_ends_the_transfer() {
    let (ended, mut on_ended) = mpsc::channel(1);
    let server = serve(move |_| {
        let ended = ended.clone();
        async move {
            let (chunks, receiver) = mpsc::channel(1);
            tokio::spawn(async move {
                while chunks.send(Bytes::from("chunk")).await.is_ok() {
                    sleep(Duration::from_millis(10)).await;
                }
                ended.send(()).await.unwrap();
            });
            streaming(receiver)
        }
    })
    .await;
    let worker = Fake::ready().worker();

    let response = worker.fetch(get(&server.url("/"))).await.unwrap();
    let mut body = response.into_body();
    body.next_chunk().await.unwrap().unwrap();
    drop(body);

    timeout(PROMPTLY, on_ended.recv()).await.unwrap().unwrap();
}

#[tokio::test]
async fn keeps_response_headers_in_order_and_through_a_change() {
    let server = serve(|_| async {
        let mut response = text(StatusCode::OK, "ok");
        let headers = response.headers_mut();
        headers.append("x-first", "1".parse().unwrap());
        headers.append("x-twice", "a".parse().unwrap());
        headers.append("x-twice", "b".parse().unwrap());
        response
    })
    .await;
    let worker = Fake::ready().worker();

    let response = worker.fetch(get(&server.url("/"))).await.unwrap();
    let mut headers = response.headers().clone();
    assert_eq!(headers.get("X-First"), Some(&b"1"[..]));
    assert_eq!(
        headers.get_all("x-twice").collect::<Vec<_>>(),
        [&b"a"[..], &b"b"[..]]
    );
    assert_eq!(&headers, response.headers());
    headers.insert("x-first", "2").unwrap();
    headers.append("x-added", "3").unwrap();
    assert_eq!(headers.get("x-first"), Some(&b"2"[..]));
    assert_eq!(
        headers.get_all("x-twice").collect::<Vec<_>>(),
        [&b"a"[..], &b"b"[..]]
    );
    assert_eq!(headers.len(), response.headers().len() + 1);
    assert_ne!(&headers, response.headers());
    assert_eq!(response.headers().get("x-first"), Some(&b"1"[..]));
}

#[tokio::test]
async fn rejects_userinfo_and_other_schemes() {
    let worker = Fake::ready().worker();
    for url in ["http://user:pass@localhost:1/", "ftp://localhost/"] {
        let error = worker.fetch(get(url)).await.unwrap_err();
        assert_eq!(error.code(), ErrorCode::Unsupported, "{url}");
    }
}

struct Chain {
    root: Vec<u8>,
    leaf: Vec<u8>,
    key: Vec<u8>,
}

fn chain() -> Chain {
    let alg = &rcgen::PKCS_ECDSA_P256_SHA256;
    let root_key = KeyPair::generate_for(alg).unwrap();
    let mut root_params = CertificateParams::new(Vec::<String>::new()).unwrap();
    root_params
        .distinguished_name
        .push(DnType::CommonName, "anon-rpc test root");
    root_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    root_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let root = root_params.self_signed(&root_key).unwrap();
    let leaf_key = KeyPair::generate_for(alg).unwrap();
    let mut leaf_params = CertificateParams::new(vec!["localhost".to_owned()]).unwrap();
    leaf_params
        .distinguished_name
        .push(DnType::CommonName, "anon-rpc test leaf");
    let leaf = leaf_params
        .signed_by(&leaf_key, &Issuer::new(root_params, root_key))
        .unwrap();
    Chain {
        root: root.der().to_vec(),
        leaf: leaf.der().to_vec(),
        key: leaf_key.serialize_der(),
    }
}

fn tls_server(chain: &Chain) -> u16 {
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(chain.key.clone()));
    let config = rustls::ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(vec![CertificateDer::from(chain.leaf.clone())], key)
        .unwrap();
    let config = Arc::new(config);
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(stream) = stream else { return };
            let config = config.clone();
            std::thread::spawn(move || serve_tls(config, stream));
        }
    });
    port
}

fn serve_tls(config: Arc<rustls::ServerConfig>, stream: std::net::TcpStream) {
    let Ok(connection) = rustls::ServerConnection::new(config) else {
        return;
    };
    let mut tls = rustls::StreamOwned::new(connection, stream);
    let mut head = Vec::new();
    let mut byte = [0_u8; 1];
    while !head.ends_with(b"\r\n\r\n") {
        match tls.read(&mut byte) {
            Ok(1) => head.push(byte[0]),
            _ => return,
        }
    }
    let _ = tls.write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\nconnection: close\r\n\r\nok");
    tls.conn.send_close_notify();
    let _ = tls.flush();
}

#[tokio::test]
async fn fetches_over_tls_from_a_server_its_roots_trust() {
    let chain = chain();
    let port = tls_server(&chain);
    let worker = Fake::ready().worker_trusting(&chain.root);

    let response = worker
        .fetch(get(&format!("https://localhost:{port}/")))
        .await
        .unwrap();

    assert_eq!(response.status(), 200);
    assert_eq!(read_text(response).await, "ok");
}

#[tokio::test]
async fn workers_built_from_one_set_of_roots_each_fetch_over_tls() {
    let chain = chain();
    let roots = TlsRoots::from_der_roots(&chain.root).unwrap();
    let fake = Fake::ready();
    let workers = [fake.worker_sharing(&roots), fake.worker_sharing(&roots)];
    drop(roots);

    for worker in workers {
        let port = tls_server(&chain);
        let response = worker
            .fetch(get(&format!("https://localhost:{port}/")))
            .await
            .unwrap();
        assert_eq!(read_text(response).await, "ok");
    }
}

#[tokio::test]
async fn rejects_roots_that_are_not_der_certificates() {
    let error = TlsRoots::from_der_roots(b"not a certificate").unwrap_err();
    assert_eq!(error.code(), ErrorCode::InternalError, "{error}");
}

#[tokio::test]
async fn rejects_a_certificate_outside_the_mozilla_roots() {
    let port = tls_server(&chain());
    let worker = Fake::ready().worker();

    let error = worker
        .fetch(get(&format!("https://localhost:{port}/")))
        .await
        .unwrap_err();

    assert_eq!(error.code(), ErrorCode::ProtocolError, "{error}");
}

#[tokio::test]
async fn reuses_connections_within_a_worker_and_never_across_workers() {
    let server = ok_server().await;
    let fake = Fake::ready();
    let first = fake.worker();
    let second = fake.worker();
    let fetch = |worker: &AnonRpcWorker| {
        let request = get(&server.url("/"));
        let worker = worker.clone();
        async move {
            let response = worker.fetch(request).await.unwrap();
            assert_eq!(read_text(response).await, "ok");
            sleep(CHECKIN).await;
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

const CONCURRENT_CONNECTIONS: usize = 4 * poll_loop::HELPERS_MAX as usize;

#[tokio::test]
async fn opens_more_connections_at_once_than_the_network_loop_has_helper_threads() {
    let barrier = Arc::new(Barrier::new(CONCURRENT_CONNECTIONS));
    let server = serve(move |_| {
        let barrier = barrier.clone();
        async move {
            barrier.wait().await;
            text(StatusCode::OK, "ok")
        }
    })
    .await;
    let worker = Fake::ready().worker();
    let calls: Vec<_> = (0..CONCURRENT_CONNECTIONS)
        .map(|_| {
            let request = get(&server.url("/"));
            let worker = worker.clone();
            tokio::spawn(async move {
                worker
                    .fetch(request)
                    .await
                    .map(|response| response.status())
            })
        })
        .collect();
    for call in calls {
        let status = timeout(PROMPTLY, call).await.unwrap().unwrap();
        assert_eq!(status.map_err(|error| error.to_string()), Ok(200));
    }
    assert_eq!(server.connections(), CONCURRENT_CONNECTIONS);
}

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

fn post(url: &str, body: &'static str) -> Request {
    Request::post(url).with_body(body)
}

#[tokio::test]
async fn fails_a_written_request_whose_connection_closes_with_network_error() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    let (bodies, mut received) = mpsc::unbounded_channel();
    tokio::spawn(async move {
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
    sleep(CHECKIN).await;
    let error = worker.fetch(post(&url, "b")).await.unwrap_err();

    assert_eq!(error.code(), ErrorCode::NetworkError);
    sleep(CHECKIN).await;
    let mut seen = Vec::new();
    while let Ok(body) = received.try_recv() {
        seen.push(body);
    }
    assert_eq!(seen, ["a", "b"]);
}

#[tokio::test]
async fn sends_on_a_new_connection_when_the_server_closed_the_idle_one() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    let (closed, on_closed) = oneshot::channel();
    let (bodies, mut received) = mpsc::unbounded_channel();
    tokio::spawn(async move {
        let (mut stream, _) = listener.accept().await.unwrap();
        bodies.send(request_body(&mut stream).await).unwrap();
        stream
            .write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 5\r\n\r\nfirst")
            .await
            .unwrap();
        stream.shutdown().await.unwrap();
        drop(stream);
        closed.send(()).unwrap();
        let (mut stream, _) = listener.accept().await.unwrap();
        bodies.send(request_body(&mut stream).await).unwrap();
        stream
            .write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 6\r\n\r\nsecond")
            .await
            .unwrap();
        std::future::pending::<()>().await;
    });
    let worker = Fake::ready().worker();
    let url = format!("http://localhost:{port}/");

    let response = worker.fetch(post(&url, "a")).await.unwrap();
    assert_eq!(read_text(response).await, "first");
    on_closed.await.unwrap();
    sleep(CHECKIN).await;
    let response = timeout(PROMPTLY, worker.fetch(post(&url, "b")))
        .await
        .unwrap()
        .unwrap();

    assert_eq!(read_text(response).await, "second");
    assert_eq!(received.recv().await.unwrap(), "a");
    assert_eq!(received.recv().await.unwrap(), "b");
}

#[tokio::test]
async fn opens_a_connection_once_when_its_stream_fails() {
    let server = ok_server().await;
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
    let server = ok_server().await;
    let fake = Fake::ready();
    let worker = fake.worker();
    worker.ready().await.unwrap();
    let isolations = fake.isolations();
    let call = |request| async {
        let response = worker.fetch(request).await.unwrap();
        assert_eq!(read_text(response).await, "ok");
        sleep(CHECKIN).await;
    };

    call(keyed(&server.url("/"), "a")).await;
    call(keyed(&server.url("/"), "a")).await;
    assert_eq!(server.connections(), 1);
    assert_eq!(fake.isolations(), isolations + 1);
    call(keyed(&server.url("/"), "b")).await;
    assert_eq!(server.connections(), 2);
    assert_eq!(fake.isolations(), isolations + 2);
    call(get(&server.url("/"))).await;
    assert_eq!(server.connections(), 3);
    assert_eq!(fake.isolations(), isolations + 2);
    assert_eq!(worker.isolation_keys_for_tests().await, ["a", "b"]);
}

#[tokio::test]
async fn refuses_an_isolation_key_that_is_not_a_short_string() {
    let worker = Fake::ready().worker();
    let options = |key| Value::Map(vec![("isolationKey".into(), key)]);
    for fields in [
        vec![("anonOptions".into(), options(Value::String(String::new())))],
        vec![(
            "anonOptions".into(),
            options(Value::String("k".repeat(257))),
        )],
        vec![("anonOptions".into(), options(Value::Number(1.0)))],
        vec![("anonOptions".into(), Value::String("account-1".into()))],
        vec![("isolationKey".into(), Value::String("account-1".into()))],
    ] {
        let request = get("http://a.invalid/").with_fields(anon_rpc::RequestFields(fields));
        let error = worker.fetch(request).await.unwrap_err();
        assert_eq!(error.code(), ErrorCode::Unsupported);
    }
    let longest = get("http://a.invalid/").with_fields(anon_options(&"k".repeat(256)));
    let error = worker.fetch(longest).await.unwrap_err();
    assert_ne!(error.code(), ErrorCode::Unsupported, "{error}");
}

const DRIVEN_ROUNDS: u32 = 16;

fn driven_fetches(runtime: &poll_loop::Runtime, worker: &AnonRpcWorker, url: &str) {
    let mut driver = runtime.driver().expect("a driver on this thread");
    for _ in 0..DRIVEN_ROUNDS {
        driver.block_on(async {
            let response = worker.fetch(get(url)).await.unwrap();
            assert_eq!(read_text(response).await, "ok");
        });
    }
}

#[cfg(any(target_vendor = "apple", target_os = "linux", target_os = "android"))]
#[tokio::test(flavor = "multi_thread")]
async fn callers_with_and_without_a_driver_share_one_connection() {
    let server = ok_server().await;
    let config = poll_loop::RuntimeConfig {
        name: "anon-rpc-test-driven".to_owned(),
        storage_dir: None,
    };
    let runtime = poll_loop::Runtime::start(config).unwrap();
    let fake = Fake::ready_on(Arc::new(runtime.clone()));
    let worker = fake.worker();
    worker.ready().await.unwrap();
    let url = server.url("/");
    for _ in 0..2 {
        let driven = (runtime.clone(), worker.clone(), url.clone());
        tokio::task::spawn_blocking(move || driven_fetches(&driven.0, &driven.1, &driven.2))
            .await
            .unwrap();
        let response = worker.fetch(get(&url)).await.unwrap();
        assert_eq!(read_text(response).await, "ok");
        sleep(CHECKIN).await;
    }
    assert_eq!(
        server.connections(),
        1,
        "the connection moves between callers"
    );
    assert!(
        fake.worker().driver().is_err(),
        "a worker on a shared network has no loop of its own"
    );
}
