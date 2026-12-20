#![expect(
    clippy::disallowed_methods,
    reason = "the checks run their rustls servers on threads of their own"
)]

mod support;

use std::future::poll_fn;
use std::io::{ErrorKind, Read, Write};
use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream};
use std::sync::Arc;
use std::thread::{self, JoinHandle};

use poll_loop::{ByteStream, Net, NetError, Runtime, RuntimeConfig};
use rustls::{ServerConfig, ServerConnection, StreamOwned};
use support::{Chain, block_on, chain, exchange, pattern, read_to_end, server_config};
use tls_client::AlertDescription;
use tls_stream::{HANDSHAKE_BYTES_MAX, TlsConfig, TlsError, TlsStream, connect};

const HOST: &str = "rpc.test";
const LARGE_BYTES: usize = 8 << 20;

#[derive(Debug)]
struct Served {
    alpn: Option<Vec<u8>>,
    version: Option<rustls::ProtocolVersion>,
    group: Option<rustls::NamedGroup>,
    received: Vec<u8>,
    close_notify: bool,
}

type Tls = StreamOwned<ServerConnection, TcpStream>;

fn runtime() -> (Runtime, Arc<dyn Net>) {
    let runtime = Runtime::start(RuntimeConfig {
        name: "tls-stream-test".to_owned(),
        storage_dir: None,
    })
    .expect("the loop starts");
    let net: Arc<dyn Net> = Arc::new(runtime.clone());
    (runtime, net)
}

fn listen() -> (TcpListener, SocketAddr) {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a loopback listener");
    let address = listener.local_addr().expect("its address");
    (listener, address)
}

fn serve<T: Send + 'static>(
    config: Arc<ServerConfig>,
    behave: impl FnOnce(&mut Tls) -> T + Send + 'static,
) -> (SocketAddr, JoinHandle<T>) {
    let (listener, address) = listen();
    let server = thread::spawn(move || {
        let (socket, _) = listener.accept().expect("a client");
        let connection = ServerConnection::new(config).expect("a server connection");
        let mut tls = StreamOwned::new(connection, socket);
        behave(&mut tls)
    });
    (address, server)
}

fn echo_until_close(tls: &mut Tls) -> Served {
    let mut received = Vec::new();
    let mut buffer = vec![0_u8; 64 * 1024];
    let close_notify = loop {
        match tls.read(&mut buffer) {
            Ok(0) => break true,
            Ok(read) => {
                received.extend_from_slice(&buffer[..read]);
                tls.write_all(&buffer[..read]).expect("the echo");
            }
            Err(error) if error.kind() == ErrorKind::UnexpectedEof => break false,
            Err(_) => break false,
        }
    };
    if close_notify {
        tls.conn.send_close_notify();
        tls.flush().ok();
    }
    Served {
        alpn: tls.conn.alpn_protocol().map(<[u8]>::to_vec),
        version: tls.conn.protocol_version(),
        group: tls
            .conn
            .negotiated_key_exchange_group()
            .map(rustls::crypto::SupportedKxGroup::name),
        received,
        close_notify,
    }
}

fn trusting(chain: &Chain) -> Arc<TlsConfig> {
    TlsConfig::from_der_roots(&chain.root).expect("the test root")
}

async fn open(
    net: &Arc<dyn Net>,
    config: &Arc<TlsConfig>,
    address: SocketAddr,
    name: &str,
) -> Result<TlsStream<Box<dyn ByteStream>>, TlsError> {
    let stream = net.connect(address).await.map_err(TlsError::Net)?;
    connect(config, name, stream, net).await
}

#[test]
fn tls13_echoes_with_alpn_and_close_notify() {
    let chain = chain(&rcgen::PKCS_ECDSA_P256_SHA256, &[HOST]);
    let (address, server) = serve(
        server_config(&chain, &[&rustls::version::TLS13]),
        echo_until_close,
    );
    let (runtime, net) = runtime();
    let config = trusting(&chain);
    let echoed = block_on(async {
        let mut tls = open(&net, &config, address, HOST)
            .await
            .expect("a handshake");
        let sent = pattern(100_000, 7);
        let echoed = exchange(&mut tls, &sent).await.expect("the echo");
        poll_fn(|cx| tls.poll_close(cx))
            .await
            .expect("close_notify");
        assert_eq!(read_to_end(&mut tls, 0).await, Ok(Vec::new()));
        echoed == sent
    });
    let report = server.join().expect("the server");
    assert!(echoed, "the echo matches");
    assert_eq!(report.alpn.as_deref(), Some(&b"http/1.1"[..]));
    assert_eq!(report.version, Some(rustls::ProtocolVersion::TLSv1_3));
    assert_eq!(
        report.group,
        Some(rustls::NamedGroup::X25519),
        "a server without ML-KEM takes the X25519 share, with no HelloRetryRequest"
    );
    assert_eq!(report.received.len(), 100_000);
    assert!(report.close_notify, "the server saw close_notify");
    runtime.shutdown();
}

#[test]
fn large_transfers_cross_both_ways() {
    let chain = chain(&rcgen::PKCS_ECDSA_P256_SHA256, &[HOST]);
    let (address, server) = serve(
        server_config(&chain, &[&rustls::version::TLS13]),
        echo_until_close,
    );
    let (runtime, net) = runtime();
    let config = trusting(&chain);
    let sent = pattern(LARGE_BYTES, 3);
    let echoed = block_on(async {
        let mut tls = open(&net, &config, address, HOST)
            .await
            .expect("a handshake");
        let echoed = exchange(&mut tls, &sent).await.expect("the echo");
        poll_fn(|cx| tls.poll_close(cx))
            .await
            .expect("close_notify");
        echoed
    });
    assert!(echoed == sent, "every byte comes back in order");
    assert!(server.join().expect("the server").close_notify);
    runtime.shutdown();
}

#[test]
fn server_close_notify_reads_as_the_end() {
    let chain = chain(&rcgen::PKCS_ECDSA_P256_SHA256, &[HOST]);
    let body = pattern(50_000, 1);
    let sent = body.clone();
    let (address, server) = serve(
        server_config(&chain, &[&rustls::version::TLS13]),
        move |tls| {
            tls.write_all(&sent).expect("the body");
            tls.conn.send_close_notify();
            tls.flush().expect("close_notify");
        },
    );
    let (runtime, net) = runtime();
    let config = trusting(&chain);
    let received = block_on(async {
        let mut tls = open(&net, &config, address, HOST)
            .await
            .expect("a handshake");
        read_to_end(&mut tls, body.len()).await
    });
    assert_eq!(received, Ok(body));
    server.join().expect("the server");
    runtime.shutdown();
}

#[test]
fn a_cut_without_close_notify_is_an_error() {
    let chain = chain(&rcgen::PKCS_ECDSA_P256_SHA256, &[HOST]);
    let body = pattern(30_000, 2);
    let sent = body.clone();
    let (address, server) = serve(
        server_config(&chain, &[&rustls::version::TLS13]),
        move |tls| {
            tls.write_all(&sent).expect("the body");
            tls.flush().expect("the records");
            tls.sock.shutdown(std::net::Shutdown::Both).ok();
        },
    );
    let (runtime, net) = runtime();
    let config = trusting(&chain);
    let received = block_on(async {
        let mut tls = open(&net, &config, address, HOST)
            .await
            .expect("a handshake");
        let mut got = vec![0_u8; body.len()];
        let mut filled = 0;
        while filled < got.len() {
            let read = poll_fn(|cx| tls.poll_read(cx, &mut got[filled..]))
                .await
                .expect("the body");
            assert!(read > 0, "the body arrives before the cut");
            filled += read;
        }
        let after = read_to_end(&mut tls, 0).await;
        (got, after)
    });
    assert_eq!(received.0, body);
    assert_eq!(received.1, Err(NetError::Io(ErrorKind::UnexpectedEof)));
    server.join().expect("the server");
    runtime.shutdown();
}

fn refused(server: Arc<ServerConfig>, trust: &Arc<TlsConfig>, name: &str) -> TlsError {
    let (address, handle) = serve(server, |tls| {
        let mut buffer = [0_u8; 1024];
        let _ = tls.read(&mut buffer);
    });
    let (runtime, net) = runtime();
    let error = block_on(open(&net, trust, address, name))
        .err()
        .expect("the handshake fails");
    handle.join().expect("the server");
    runtime.shutdown();
    error
}

#[test]
fn a_wrong_name_is_a_certificate_failure() {
    let chain = chain(&rcgen::PKCS_ECDSA_P256_SHA256, &[HOST]);
    let error = refused(
        server_config(&chain, &[&rustls::version::TLS13]),
        &trusting(&chain),
        "other.test",
    );
    assert_eq!(
        error,
        TlsError::Certificate(x509_verify::Error::HostnameMismatch)
    );
    assert!(error.is_protocol_violation());
}

#[test]
fn an_untrusted_root_is_a_certificate_failure() {
    let chain = chain(&rcgen::PKCS_ECDSA_P256_SHA256, &[HOST]);
    let error = refused(
        server_config(&chain, &[&rustls::version::TLS13]),
        &TlsConfig::mozilla().expect("the Mozilla roots"),
        HOST,
    );
    assert_eq!(
        error,
        TlsError::Certificate(x509_verify::Error::UnknownIssuer)
    );
    assert!(error.is_protocol_violation());
}

#[test]
fn a_tls12_only_server_is_refused_for_now() {
    let chain = chain(&rcgen::PKCS_ECDSA_P256_SHA256, &[HOST]);
    let error = refused(
        server_config(&chain, &[&rustls::version::TLS12]),
        &trusting(&chain),
        HOST,
    );
    assert!(error.is_protocol_violation(), "{error:?}");
    assert_eq!(
        error,
        TlsError::Protocol(tls_client::Error::Peer(AlertDescription::ProtocolVersion))
    );
}

#[test]
fn an_ip_literal_name_connects() {
    let chain = chain(&rcgen::PKCS_ECDSA_P256_SHA256, &["127.0.0.1"]);
    let (address, server) = serve(
        server_config(&chain, &[&rustls::version::TLS13]),
        echo_until_close,
    );
    let (runtime, net) = runtime();
    let config = trusting(&chain);
    block_on(async {
        let mut tls = open(&net, &config, address, "127.0.0.1")
            .await
            .expect("a handshake");
        assert_eq!(exchange(&mut tls, b"ping").await, Ok(b"ping".to_vec()));
        poll_fn(|cx| tls.poll_close(cx))
            .await
            .expect("close_notify");
    });
    assert!(server.join().expect("the server").close_notify);
    runtime.shutdown();
}

fn raw_server(reply: impl FnOnce(&mut TcpStream) + Send + 'static) -> (SocketAddr, JoinHandle<()>) {
    let (listener, address) = listen();
    let server = thread::spawn(move || {
        let (mut socket, _) = listener.accept().expect("a client");
        let mut hello = [0_u8; 512];
        let _ = socket.read(&mut hello);
        reply(&mut socket);
    });
    (address, server)
}

fn refused_by_raw(reply: impl FnOnce(&mut TcpStream) + Send + 'static) -> TlsError {
    let (address, server) = raw_server(reply);
    let (runtime, net) = runtime();
    let config = TlsConfig::mozilla().expect("the Mozilla roots");
    let error = block_on(open(&net, &config, address, HOST))
        .err()
        .expect("the handshake fails");
    server.join().expect("the server");
    runtime.shutdown();
    error
}

#[test]
fn garbage_is_a_protocol_violation() {
    let error = refused_by_raw(|socket| {
        socket
            .write_all(b"HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\n\r\n")
            .ok();
    });
    assert_eq!(
        error,
        TlsError::Protocol(tls_client::Error::Local(
            AlertDescription::RecordOverflow,
            tls_client::Reason::RecordOverflow
        ))
    );
    assert!(error.is_protocol_violation());
}

#[test]
fn a_handshake_past_its_byte_bound_is_refused() {
    let error = refused_by_raw(|socket| {
        let warning = [21_u8, 3, 3, 0, 2, 1, 90];
        let flood: Vec<u8> = warning
            .iter()
            .copied()
            .cycle()
            .take(64 * 1024 * 7)
            .collect();
        let mut written = 0_usize;
        while written <= HANDSHAKE_BYTES_MAX as usize {
            if socket.write_all(&flood).is_err() {
                return;
            }
            written += flood.len();
        }
    });
    assert_eq!(error, TlsError::HandshakeBytes);
    assert!(error.is_protocol_violation());
}

#[test]
fn a_refused_transport_is_a_network_failure() {
    let (listener, address) = listen();
    drop(listener);
    let (runtime, net) = runtime();
    let config = TlsConfig::mozilla().expect("the Mozilla roots");
    let error = block_on(open(&net, &config, address, HOST))
        .err()
        .expect("no connection");
    assert!(matches!(error, TlsError::Net(_)), "{error:?}");
    assert!(!error.is_protocol_violation());
    runtime.shutdown();
}

#[test]
fn a_bad_server_name_is_refused_before_any_byte() {
    let (runtime, net) = runtime();
    let config = TlsConfig::mozilla().expect("the Mozilla roots");
    let (listener, address) = listen();
    let error = block_on(async {
        let stream = net.connect(address).await.expect("a connection");
        connect(&config, "bad name", stream, &net).await.err()
    });
    drop(listener);
    assert_eq!(error, Some(TlsError::ServerName));
    runtime.shutdown();
}
