#![expect(
    clippy::disallowed_types,
    reason = "the servers count connections and bytes in atomics the parent reads, and a hyper caller keeps its clients behind a mutex"
)]

mod counting;

use std::future::{Future, poll_fn};
use std::io;
use std::net::{Ipv4Addr, SocketAddr, TcpListener};
use std::pin::{Pin, pin};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::task::{Context, Poll};

use anon_rpc::vectors::{Events, NoEvents, Name, Network, NetworkError};
use anon_rpc::{AnonRpcWorker, Body, ErrorCode, Request, RequestFields, TlsRoots, Value};
use http_body_util::{BodyExt as _, Full};
use hyper::Uri;
use hyper::body::{Bytes, Incoming};
use hyper::rt::{Read, ReadBufCursor, Write};
use hyper_util::client::legacy::Client as Legacy;
use hyper_util::client::legacy::connect::{Connected, Connection};
use hyper_util::rt::{TokioExecutor, TokioIo};
use poll_loop::{BoxFuture, ByteStream, Net};
use rustls::client::Resumption;
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName};
use rustls::server::NoServerSessionStorage;
use rustls::{ClientConfig, RootCertStore, ServerConfig};
use tokio::io::unix::AsyncFd;
use tokio::io::{AsyncRead, AsyncWrite, Interest, ReadBuf};
use tokio::net::TcpStream;
use tokio_rustls::{TlsAcceptor, TlsConnector};

const HOST: &str = "localhost";
const REQUEST: &[u8] = br#"{"jsonrpc":"2.0","id":1,"method":"eth_getBalance","params":["0x00000000219ab540356cbb839cbe05303d7705fa","latest"]}"#;
const RESPONSE: &[u8] = br#"{"jsonrpc":"2.0","id":1,"result":"0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001"}"#;
const WAVE: [u32; 7] = [15, 4, 11, 5, 13, 10, 13];
const ORIGINS: u32 = 7;
const ONE_ROUNDS: u32 = 200;
const BURST_ROUNDS: u32 = 30;
const WARM_ROUNDS: u32 = 200;
const BIG_ROUNDS: u32 = 20;
const IDLE_ROUNDS: u32 = 40;
const BIG_BYTES: usize = 1 << 20;
const CELL_BYTES: f64 = 498.0;
const REPETITIONS: usize = 5;
const SERVER_THREADS: usize = 4;
const TURNS_MAX: u32 = 64;
const CHILD_LIMIT_S: u64 = 10;
const HUNG_EXIT: i32 = 3;
const HUNG_RETRIES: u32 = 40;
const CLIENTS: [&str; 4] = ["anon-rpc", "hyper-h1", "hyper-alpn", "hyper-h2only"];
const NAMED_ONLY: [&str; 2] = ["anon-rpc-mt", "anon-rpc-host"];
const MT_THREADS: usize = 4;
const SETTLE_MS: u64 = 20;
const SCENARIOS: [&str; 13] = [
    "one",
    "warm",
    "big",
    "big-h2",
    "page",
    "page-h2",
    "idle",
    "burst",
    "late",
    "warm-lone",
    "warm-burst",
    "regroup",
    "lone-again",
];
const OURS_ONLY: [&str; 3] = ["big-h2", "page-h2", "late"];
const PAGE_ENV: &str = "BURST_PAGE";

fn calls_per_round(scenario: &str) -> u32 {
    if matches!(scenario, "burst" | "late") {
        WAVE.iter().sum()
    } else if scenario == "warm-lone" {
        ORIGINS
    } else if scenario == "warm-burst" {
        WAVE.iter().sum::<u32>() + ORIGINS
    } else if scenario == "regroup" {
        WAVE.iter().sum::<u32>() + 4 * ORIGINS
    } else {
        1
    }
}

struct Pass {
    calls: Vec<(usize, &'static str)>,
    closes: bool,
}

fn each(count: u32, path: &'static str) -> Vec<(usize, &'static str)> {
    (0..WAVE.len())
        .flat_map(|origin| (0..count).map(move |_| (origin, path)))
        .collect()
}

fn passes(scenario: &str, round: u32) -> Vec<Pass> {
    let pass = |calls, closes| Pass { calls, closes };
    let mut passes = Vec::new();
    if scenario == "regroup" {
        passes.push(pass(each(2, "rpc"), false));
        passes.push(pass(each(1, "last"), true));
        passes.push(pass(each(1, "rpc"), false));
        let burst = WAVE.iter().enumerate();
        let calls = burst.flat_map(|(origin, count)| (0..*count).map(move |_| (origin, "rpc")));
        passes.push(pass(calls.collect(), false));
    } else if round == u32::MAX {
        passes.push(pass(vec![(0, "rpc"), (0, "rpc")], false));
        passes.push(pass(vec![(0, "last")], true));
    } else {
        passes.push(pass(vec![(0, "last")], true));
    }
    passes
}

fn in_passes(scenario: &str) -> bool {
    matches!(scenario, "regroup" | "lone-again")
}

fn reused(scenario: &str) -> bool {
    matches!(scenario, "warm" | "big" | "big-h2" | "page" | "page-h2")
}

fn path(scenario: &str) -> &'static str {
    if scenario.starts_with("big") {
        "big"
    } else if scenario.starts_with("page") {
        "page"
    } else {
        "rpc"
    }
}

fn expected(scenario: &str) -> usize {
    if scenario.starts_with("big") {
        BIG_BYTES
    } else if scenario.starts_with("page") {
        page().expect("BURST_PAGE names the page").plain.len()
    } else {
        RESPONSE.len()
    }
}

struct Page {
    plain: Bytes,
    gzip: Bytes,
}

fn page() -> Option<Page> {
    let plain = std::env::var_os(PAGE_ENV)?;
    let mut gzip = plain.clone();
    gzip.push(".gz");
    Some(Page {
        plain: Bytes::from(std::fs::read(plain).expect("the page")),
        gzip: Bytes::from(std::fs::read(gzip).expect("the page's gzip")),
    })
}

fn rounds(scenario: &str) -> u32 {
    if let Some(rounds) = std::env::var("BURST_ROUNDS")
        .ok()
        .and_then(|text| text.parse().ok())
    {
        return rounds;
    }
    match scenario {
        "one" => ONE_ROUNDS,
        "warm" => WARM_ROUNDS,
        "big" | "big-h2" | "page" | "page-h2" => BIG_ROUNDS,
        "idle" => IDLE_ROUNDS,
        _ => BURST_ROUNDS,
    }
}

#[derive(Default)]
struct Counts {
    connections: AtomicU64,
    h2: AtomicU64,
    bytes_up: AtomicU64,
    bytes_down: AtomicU64,
}

struct Counted {
    inner: TcpStream,
    counts: Arc<Counts>,
}

impl AsyncRead for Counted {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let this = self.get_mut();
        let before = buf.filled().len();
        let read = Pin::new(&mut this.inner).poll_read(cx, buf);
        let grew = (buf.filled().len() - before) as u64;
        this.counts.bytes_up.fetch_add(grew, Ordering::Relaxed);
        read
    }
}

impl AsyncWrite for Counted {
    fn poll_write(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        let this = self.get_mut();
        let written = Pin::new(&mut this.inner).poll_write(cx, buf);
        if let Poll::Ready(Ok(count)) = written {
            this.counts
                .bytes_down
                .fetch_add(count as u64, Ordering::Relaxed);
        }
        written
    }

    fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.get_mut().inner).poll_flush(cx)
    }

    fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.get_mut().inner).poll_shutdown(cx)
    }
}

fn server_config() -> Arc<ServerConfig> {
    let mut provider = rustls::crypto::ring::default_provider();
    provider
        .kx_groups
        .retain(|group| group.name() == rustls::NamedGroup::X25519);
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
        include_bytes!("../certs/leaf-key.der").to_vec(),
    ));
    let leaf = CertificateDer::from(include_bytes!("../certs/leaf.der").to_vec());
    let mut config = ServerConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("TLS 1.3")
        .with_no_client_auth()
        .with_single_cert(vec![leaf], key)
        .expect("the certificate");
    config.alpn_protocols = vec![b"h2".to_vec(), b"http/1.1".to_vec()];
    config.send_tls13_tickets = 0;
    config.session_storage = Arc::new(NoServerSessionStorage {});
    Arc::new(config)
}

async fn handle(
    request: hyper::Request<Incoming>,
    page: Option<Arc<Page>>,
) -> Result<hyper::Response<Full<Bytes>>, std::convert::Infallible> {
    let path = request.uri().path().to_owned();
    let gzip = request
        .headers()
        .get("accept-encoding")
        .is_some_and(|coding| coding.as_bytes() == b"gzip");
    let _ = request.into_body().collect().await;
    let mut response = hyper::Response::builder().header("content-type", "application/json");
    let body = match (path.as_str(), page) {
        ("/big", _) => Bytes::from(vec![b'0'; BIG_BYTES]),
        ("/page", Some(page)) if gzip => {
            response = response.header("content-encoding", "gzip");
            page.gzip.clone()
        }
        ("/page", Some(page)) => page.plain.clone(),
        _ => Bytes::from_static(RESPONSE),
    };
    Ok(response.body(Full::new(body)).expect("a response"))
}

fn start_servers(counts: &Arc<Counts>) -> Vec<u16> {
    let acceptor = TlsAcceptor::from(server_config());
    let listeners: Vec<TcpListener> = WAVE
        .iter()
        .map(|_| TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a listener"))
        .collect();
    let ports = listeners
        .iter()
        .map(|listener| listener.local_addr().expect("an address").port())
        .collect();
    let counts = Arc::clone(counts);
    let page = page().map(Arc::new);
    std::thread::spawn(move || {
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(SERVER_THREADS)
            .enable_all()
            .build()
            .expect("the server runtime");
        runtime.block_on(async move {
            let mut tasks = Vec::new();
            for listener in listeners {
                listener.set_nonblocking(true).expect("non-blocking");
                let listener = tokio::net::TcpListener::from_std(listener).expect("a listener");
                tasks.push(tokio::spawn(accept(
                    listener,
                    acceptor.clone(),
                    Arc::clone(&counts),
                    page.clone(),
                )));
            }
            for task in tasks {
                let _ = task.await;
            }
        });
    });
    ports
}

async fn accept(
    listener: tokio::net::TcpListener,
    acceptor: TlsAcceptor,
    counts: Arc<Counts>,
    page: Option<Arc<Page>>,
) {
    while let Ok((socket, _)) = listener.accept().await {
        socket.set_nodelay(true).expect("no delay");
        counts.connections.fetch_add(1, Ordering::Relaxed);
        let (acceptor, page) = (acceptor.clone(), page.clone());
        let counted = Counted {
            inner: socket,
            counts: Arc::clone(&counts),
        };
        tokio::spawn(async move {
            let Ok(tls) = acceptor.accept(counted).await else {
                return;
            };
            if tls.get_ref().1.alpn_protocol() == Some(b"h2") {
                tls.get_ref().0.counts.h2.fetch_add(1, Ordering::Relaxed);
            }
            let last = Arc::new(tokio::sync::Notify::new());
            let asked = Arc::clone(&last);
            let service = hyper::service::service_fn(move |request: hyper::Request<Incoming>| {
                if request.uri().path() == "/last" {
                    asked.notify_one();
                }
                handle(request, page.clone())
            });
            let builder = hyper_util::server::conn::auto::Builder::new(TokioExecutor::new());
            let mut serving = pin!(builder.serve_connection(TokioIo::new(tls), service));
            tokio::select! {
                _ = serving.as_mut() => return,
                () = last.notified() => serving.as_mut().graceful_shutdown(),
            }
            let _ = serving.await;
        });
    }
}

trait Caller: Send + Sync + 'static {
    fn round(&self, round: u32) -> impl Future<Output = Vec<usize>> + Send;
}

#[derive(Default)]
struct Hellos {
    sent: AtomicU64,
    notify: tokio::sync::Notify,
}

impl Hellos {
    async fn reach(&self, target: u64) {
        // Bound: each turn follows one written hello, and a round writes fewer than TURNS_MAX.
        for _ in 0..TURNS_MAX {
            let notified = self.notify.notified();
            if self.sent.load(Ordering::SeqCst) >= target {
                return;
            }
            notified.await;
        }
        panic!("the round's hellos never reached {target}");
    }
}

struct Hello {
    inner: Box<dyn ByteStream>,
    hellos: Arc<Hellos>,
    sent: bool,
}

impl ByteStream for Hello {
    fn poll_read(
        &mut self,
        cx: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, poll_loop::NetError>> {
        self.inner.poll_read(cx, buf)
    }

    fn poll_write(
        &mut self,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<Result<usize, poll_loop::NetError>> {
        let written = self.inner.poll_write(cx, buf);
        if !self.sent && matches!(written, Poll::Ready(Ok(count)) if count > 0) {
            self.sent = true;
            self.hellos.sent.fetch_add(1, Ordering::SeqCst);
            self.hellos.notify.notify_waiters();
        }
        written
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), poll_loop::NetError>> {
        self.inner.poll_close(cx)
    }

    fn answered(&self) -> Option<bool> {
        self.inner.answered()
    }
}

struct Loopback {
    net: Arc<dyn Net>,
    hellos: Arc<Hellos>,
}

impl Network for Loopback {
    fn name(&self) -> Name {
        Name::Tor
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(Loopback {
            net: Arc::clone(&self.net),
            hellos: Arc::clone(&self.hellos),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        Box::pin(async { Ok(()) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(
        &self,
        _host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let net = Arc::clone(&self.net);
        let hellos = Arc::clone(&self.hellos);
        Box::pin(async move {
            let inner = net
                .connect(SocketAddr::from((Ipv4Addr::LOCALHOST, port)))
                .await
                .map_err(|error| NetworkError::new(Name::Tor, ErrorCode::NetworkError, error.to_string()))?;
            let stream: Box<dyn ByteStream> = Box::new(Hello {
                inner,
                hellos,
                sent: false,
            });
            Ok(stream)
        })
    }
}

struct Ours {
    worker: Arc<AnonRpcWorker>,
    ports: Vec<u16>,
    scenario: String,
    hellos: Arc<Hellos>,
    on_host: bool,
}

fn keyed(url: String, key: &str) -> Request {
    Request::post(url)
        .header("content-type", "application/json")
        .expect("a header")
        .with_body(Body::from(REQUEST))
        .with_fields(RequestFields(vec![(
            "anonOptions".into(),
            Value::Map(vec![("isolationKey".into(), Value::String(key.into()))]),
        )]))
}

fn on_host(
    worker: &AnonRpcWorker,
    call: impl Future<Output = usize> + Send + 'static,
) -> tokio::task::JoinHandle<usize> {
    let (sender, receiver) = tokio::sync::oneshot::channel();
    let host = worker.host_loop().expect("an own worker has a host loop");
    host.spawn(Box::pin(async move {
        let _ = sender.send(call.await);
    }))
    .expect("the host loop takes the call");
    tokio::spawn(async move { receiver.await.expect("the call's size") })
}

async fn our_call(worker: Arc<AnonRpcWorker>, request: Request) -> usize {
    let response = worker.fetch(request).await.expect("a response");
    assert_eq!(response.status(), 200);
    response.into_body().bytes().await.expect("the body").len()
}

impl Ours {
    async fn in_passes(&self, round: u32) -> Vec<usize> {
        let key = if self.scenario == "lone-again" {
            String::from("again")
        } else {
            format!("round-{round}")
        };
        let mut sizes = Vec::new();
        for pass in passes(&self.scenario, round) {
            let mut calls = Vec::new();
            for (origin, path) in pass.calls {
                let url = format!("https://{HOST}:{}/{path}", self.ports[origin]);
                let call = our_call(Arc::clone(&self.worker), keyed(url, &key));
                calls.push(if self.on_host {
                    on_host(&self.worker, call)
                } else {
                    tokio::spawn(call)
                });
            }
            for call in calls {
                sizes.push(call.await.expect("a call"));
            }
            if pass.closes {
                tokio::time::sleep(std::time::Duration::from_millis(SETTLE_MS)).await;
            }
        }
        sizes
    }
}

impl Caller for Ours {
    async fn round(&self, round: u32) -> Vec<usize> {
        if in_passes(&self.scenario) {
            return self.in_passes(round).await;
        }
        let key = if reused(&self.scenario) {
            String::from("kept")
        } else {
            format!("round-{round}")
        };
        let late = self.scenario == "late";
        let hellos_before = self.hellos.sent.load(Ordering::SeqCst);
        let mut calls: Vec<tokio::task::JoinHandle<usize>> = Vec::new();
        let mut sizes = Vec::new();
        for pass in [0, 1] {
            if late && pass == 1 {
                self.hellos.reach(hellos_before + WAVE.len() as u64).await;
            }
            if self.scenario == "warm-burst" && pass == 1 {
                for call in calls.drain(..) {
                    sizes.push(call.await.expect("a call"));
                }
            }
            for (origin, count) in WAVE.iter().enumerate() {
                let count = match self.scenario.as_str() {
                    "burst" if pass == 0 => *count,
                    "late" | "warm-lone" | "warm-burst" if pass == 0 => 1,
                    "late" => count - 1,
                    "warm-burst" => *count,
                    "big-h2" | "page-h2" if origin == 0 && pass == 0 && round == u32::MAX => 2,
                    _ => u32::from(origin == 0 && pass == 0),
                };
                for _ in 0..count {
                    let url = format!(
                        "https://{HOST}:{}/{}",
                        self.ports[origin],
                        path(&self.scenario)
                    );
                    let call = our_call(Arc::clone(&self.worker), keyed(url, &key));
                    calls.push(if self.on_host {
                        on_host(&self.worker, call)
                    } else {
                        tokio::spawn(call)
                    });
                }
            }
        }
        for call in calls {
            sizes.push(call.await.expect("a call"));
        }
        sizes
    }
}

#[derive(Clone)]
struct Connector {
    tls: TlsConnector,
}

struct Tls {
    io: TokioIo<tokio_rustls::client::TlsStream<TcpStream>>,
    h2: bool,
}

impl Connection for Tls {
    fn connected(&self) -> Connected {
        if self.h2 {
            Connected::new().negotiated_h2()
        } else {
            Connected::new()
        }
    }
}

impl Read for Tls {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: ReadBufCursor<'_>,
    ) -> Poll<io::Result<()>> {
        Pin::new(&mut self.io).poll_read(cx, buf)
    }
}

impl Write for Tls {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        Pin::new(&mut self.io).poll_write(cx, buf)
    }

    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.io).poll_flush(cx)
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.io).poll_shutdown(cx)
    }
}

type Connecting = Pin<Box<dyn Future<Output = io::Result<Tls>> + Send>>;

impl tower_service::Service<Uri> for Connector {
    type Response = Tls;
    type Error = io::Error;
    type Future = Connecting;

    fn poll_ready(&mut self, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn call(&mut self, uri: Uri) -> Connecting {
        let tls = self.tls.clone();
        let port = uri.port_u16().expect("a port");
        Box::pin(async move {
            let socket = TcpStream::connect(SocketAddr::from((Ipv4Addr::LOCALHOST, port))).await?;
            socket.set_nodelay(true)?;
            let name = ServerName::try_from(HOST).expect("a name");
            let stream = tls.connect(name, socket).await?;
            let h2 = stream.get_ref().1.alpn_protocol() == Some(b"h2");
            Ok(Tls {
                io: TokioIo::new(stream),
                h2,
            })
        })
    }
}

struct Theirs {
    connector: Connector,
    h2_only: bool,
    ports: Vec<u16>,
    scenario: String,
    kept: std::sync::Mutex<Vec<Legacy<Connector, Full<Bytes>>>>,
}

impl Theirs {
    fn client(&self) -> Legacy<Connector, Full<Bytes>> {
        let mut kept = self.kept.lock().expect("the clients");
        if (reused(&self.scenario) || self.scenario == "lone-again")
            && let Some(client) = kept.first()
        {
            return client.clone();
        }
        let client = Legacy::builder(TokioExecutor::new())
            .http2_only(self.h2_only)
            .build(self.connector.clone());
        if self.scenario != "one" && self.scenario != "burst" {
            kept.push(client.clone());
        }
        client
    }
}

async fn their_call(client: Legacy<Connector, Full<Bytes>>, uri: String) -> usize {
    let request = hyper::Request::post(uri)
        .header("content-type", "application/json")
        .body(Full::new(Bytes::from_static(REQUEST)))
        .expect("a request");
    let response = client.request(request).await.expect("a response");
    assert_eq!(response.status(), 200);
    response
        .into_body()
        .collect()
        .await
        .expect("the body")
        .to_bytes()
        .len()
}

impl Theirs {
    async fn in_passes(&self, round: u32) -> Vec<usize> {
        let client = self.client();
        let mut sizes = Vec::new();
        for pass in passes(&self.scenario, round) {
            let mut calls = Vec::new();
            for (origin, path) in pass.calls {
                let uri = format!("https://{HOST}:{}/{path}", self.ports[origin]);
                calls.push(tokio::spawn(their_call(client.clone(), uri)));
            }
            for call in calls {
                sizes.push(call.await.expect("a call"));
            }
            if pass.closes {
                tokio::time::sleep(std::time::Duration::from_millis(SETTLE_MS)).await;
            }
        }
        sizes
    }
}

impl Caller for Theirs {
    async fn round(&self, round: u32) -> Vec<usize> {
        if in_passes(&self.scenario) {
            return self.in_passes(round).await;
        }
        let client = self.client();
        let mut sizes = Vec::new();
        for pass in [0, 1] {
            let mut calls = Vec::new();
            for (origin, count) in WAVE.iter().enumerate() {
                let count = match self.scenario.as_str() {
                    "burst" if pass == 0 => *count,
                    "warm-lone" | "warm-burst" if pass == 0 => 1,
                    "warm-burst" => *count,
                    _ => u32::from(origin == 0 && pass == 0),
                };
                for _ in 0..count {
                    let uri = format!(
                        "https://{HOST}:{}/{}",
                        self.ports[origin],
                        path(&self.scenario)
                    );
                    calls.push(tokio::spawn(their_call(client.clone(), uri)));
                }
            }
            for call in calls {
                sizes.push(call.await.expect("a call"));
            }
        }
        sizes
    }
}

async fn drive<C: Caller>(caller: C, scenario: &str, timed: bool) -> String {
    let wanted = expected(scenario);
    for size in caller.round(u32::MAX).await {
        assert_eq!(size, wanted);
    }
    if !timed {
        return String::from("setup");
    }
    let allocations = counting::allocations();
    let (live_before, peak_before) = counting::heap_bytes();
    for round in 0..rounds(scenario) {
        if std::env::var_os("BURST_TRACE").is_some() {
            eprintln!("round {round}");
        }
        for size in caller.round(round).await {
            assert_eq!(size, wanted);
        }
    }
    let allocations = counting::allocations() - allocations;
    let (live, peak) = counting::heap_bytes();
    let calls = u64::from(rounds(scenario) * calls_per_round(scenario));
    format!(
        "allocs/call {:.1} heap-peak {} heap-peak-before {} heap-held {}",
        float(allocations) / float(calls),
        peak,
        peak_before,
        live.saturating_sub(live_before)
    )
}

#[expect(
    deprecated,
    reason = "the AsyncFd owns the driver, so the queue it registers stays open until the registration ends"
)]
fn register(driver: poll_loop::Driver) -> AsyncFd<poll_loop::Driver> {
    AsyncFd::with_interest(driver, Interest::READABLE).expect("the driver's queue registers")
}

async fn turning<F: Future>(driver: Option<poll_loop::Driver>, work: F) -> F::Output {
    let Some(driver) = driver else {
        return work.await;
    };
    let mut queue = register(driver);
    let mut work = pin!(work);
    poll_fn(|context| {
        for _ in 0..TURNS_MAX {
            let Poll::Ready(ready) = queue.poll_read_ready_mut(context) else {
                break;
            };
            let mut guard = ready.expect("the queue's readiness");
            guard.get_inner_mut().turn();
            guard.clear_ready();
        }
        work.as_mut().poll(context)
    })
    .await
}

fn child(client: &str, scenario: &str, ports: Vec<u16>, timed: bool) -> String {
    let runtime = if client == "anon-rpc-mt" {
        tokio::runtime::Builder::new_multi_thread()
            .worker_threads(MT_THREADS)
            .enable_all()
            .build()
    } else {
        tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
    }
    .expect("a runtime");
    let scenario = scenario.to_owned();
    if client.starts_with("anon-rpc") {
        let config = poll_loop::RuntimeConfig {
            name: "anon-rpc-burst".to_owned(),
            storage_dir: None,
        };
        let loop_runtime = poll_loop::Runtime::start(config).expect("the loop");
        let driver = (std::env::var("BENCH_DRIVER").as_deref() != Ok("0"))
            .then(|| loop_runtime.driver().expect("a driver"));
        let net: Arc<dyn Net> = Arc::new(loop_runtime);
        let hellos = Arc::new(Hellos::default());
        let tor = Arc::new(Loopback {
            net: Arc::clone(&net),
            hellos: Arc::clone(&hellos),
        });
        let roots = TlsRoots::from_der_roots(include_bytes!("../certs/root.der")).expect("a root");
        let worker = Arc::new(AnonRpcWorker::for_tests(tor, Some(net), Some(&roots)));
        let caller = Ours {
            worker,
            ports,
            scenario: scenario.clone(),
            hellos,
            on_host: client == "anon-rpc-host",
        };
        return runtime.block_on(turning(driver, async move {
            caller.worker.ready().await.expect("ready");
            drive(caller, &scenario, timed).await
        }));
    }
    let mut roots = RootCertStore::empty();
    roots
        .add(CertificateDer::from(
            include_bytes!("../certs/root.der").to_vec(),
        ))
        .expect("the root");
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let mut config = ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .expect("the versions")
        .with_root_certificates(roots)
        .with_no_client_auth();
    config.alpn_protocols = if client == "hyper-h1" {
        vec![b"http/1.1".to_vec()]
    } else {
        vec![b"h2".to_vec(), b"http/1.1".to_vec()]
    };
    config.resumption = Resumption::disabled();
    let caller = Theirs {
        connector: Connector {
            tls: TlsConnector::from(Arc::new(config)),
        },
        h2_only: client == "hyper-h2only",
        ports,
        scenario: scenario.clone(),
        kept: std::sync::Mutex::new(Vec::new()),
    };
    runtime.block_on(drive(caller, &scenario, timed))
}

struct Measured {
    inner: String,
    instructions: u64,
    peak_bytes: u64,
    connections: u64,
    h2: u64,
    bytes_up: u64,
    bytes_down: u64,
    retries: u32,
}

fn field(report: &str, name: &str) -> u64 {
    report
        .lines()
        .find_map(|line| line.trim().strip_suffix(name)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn measure(client: &str, scenario: &str, ports: &str, counts: &Counts, timed: bool) -> Measured {
    for retries in 0..HUNG_RETRIES {
        if let Some(mut measured) = attempt(client, scenario, ports, counts, timed) {
            measured.retries = retries;
            return measured;
        }
        eprintln!("{client} {scenario}: a child hung and was retried");
    }
    panic!("{client} {scenario}: every attempt hung");
}

fn attempt(
    client: &str,
    scenario: &str,
    ports: &str,
    counts: &Counts,
    timed: bool,
) -> Option<Measured> {
    let connections = counts.connections.load(Ordering::SeqCst);
    let h2 = counts.h2.load(Ordering::SeqCst);
    let up = counts.bytes_up.load(Ordering::SeqCst);
    let down = counts.bytes_down.load(Ordering::SeqCst);
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(std::env::current_exe().expect("this program"))
        .args([
            "child",
            client,
            scenario,
            ports,
            if timed { "timed" } else { "setup" },
        ])
        .output()
        .expect("/usr/bin/time runs");
    let report = String::from_utf8_lossy(&output.stderr);
    std::thread::sleep(std::time::Duration::from_millis(200));
    if output.status.code() == Some(HUNG_EXIT) {
        return None;
    }
    assert!(output.status.success(), "{client} {scenario}: {report}");
    Some(Measured {
        inner: String::from_utf8_lossy(&output.stdout).trim().to_owned(),
        instructions: field(&report, "instructions retired"),
        peak_bytes: field(&report, "peak memory footprint"),
        connections: counts.connections.load(Ordering::SeqCst) - connections,
        h2: counts.h2.load(Ordering::SeqCst) - h2,
        bytes_up: counts.bytes_up.load(Ordering::SeqCst) - up,
        bytes_down: counts.bytes_down.load(Ordering::SeqCst) - down,
        retries: 0,
    })
}

fn word_after(inner: &str, name: &str) -> f64 {
    let words: Vec<&str> = inner.split_whitespace().collect();
    words
        .iter()
        .position(|word| *word == name)
        .and_then(|at| words.get(at + 1))
        .and_then(|word| word.parse().ok())
        .unwrap_or(0.0)
}

#[expect(
    clippy::cast_precision_loss,
    reason = "counts in a benchmark report stay far below 2^52"
)]
fn float(value: u64) -> f64 {
    value as f64
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}

fn per_round(
    timed: &[Measured],
    setup: &[Measured],
    rounds: f64,
    count: impl Fn(&Measured) -> u64,
) -> f64 {
    let base = median(setup.iter().map(|run| float(count(run))).collect());
    median(
        timed
            .iter()
            .map(|run| (float(count(run)) - base) / rounds)
            .collect(),
    )
}

fn row(client: &str, scenario: &str, ports: &str, counts: &Counts) {
    let mut timed = Vec::new();
    let mut setup = Vec::new();
    for _ in 0..REPETITIONS {
        timed.push(measure(client, scenario, ports, counts, true));
        setup.push(measure(client, scenario, ports, counts, false));
    }
    let calls = f64::from(rounds(scenario) * calls_per_round(scenario));
    let rounds = f64::from(rounds(scenario));
    let base = median(setup.iter().map(|run| float(run.instructions)).collect());
    let instructions = median(
        timed
            .iter()
            .map(|run| (float(run.instructions) - base) / calls)
            .collect(),
    );
    let allocations = median(
        timed
            .iter()
            .map(|run| word_after(&run.inner, "allocs/call"))
            .collect(),
    );
    let heap = median(
        timed
            .iter()
            .map(|run| {
                if scenario == "idle" {
                    return word_after(&run.inner, "heap-held") / rounds;
                }
                (word_after(&run.inner, "heap-peak") - word_after(&run.inner, "heap-peak-before"))
                    / f64::from(calls_per_round(scenario))
            })
            .collect(),
    );
    let peak = median(
        timed
            .iter()
            .map(|run| float(run.peak_bytes) / 1024.0)
            .collect(),
    );
    let handshakes = per_round(&timed, &setup, rounds, |run| run.connections);
    let h2 = per_round(&timed, &setup, rounds, |run| run.h2);
    let up = per_round(&timed, &setup, rounds, |run| run.bytes_up);
    let down = per_round(&timed, &setup, rounds, |run| run.bytes_down);
    let retries: u32 = timed.iter().chain(&setup).map(|run| run.retries).sum();
    let streams = handshakes.max(1.0);
    let cells_up = (up / streams / CELL_BYTES).ceil() * streams;
    let cells_down = (down / streams / CELL_BYTES).ceil() * streams;
    println!(
        "| {scenario} | {client} | {instructions:.0} | {allocations:.1} | {heap:.0} | {peak:.0} | {handshakes:.1} | {h2:.1} | {up:.0} | {down:.0} | {cells_up:.0} | {cells_down:.0} | {retries} |"
    );
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if let [mode, client, scenario, ports, timed] = arguments.as_slice()
        && mode == "child"
    {
        std::thread::spawn(|| {
            std::thread::sleep(std::time::Duration::from_secs(CHILD_LIMIT_S));
            std::process::exit(HUNG_EXIT);
        });
        let ports = ports
            .split(',')
            .map(|port| port.parse().expect("a port"))
            .collect();
        println!("{}", child(client, scenario, ports, timed == "timed"));
        return;
    }
    let counts = Arc::new(Counts::default());
    let ports: Vec<String> = start_servers(&counts).iter().map(u16::to_string).collect();
    let ports = ports.join(",");
    if arguments.first().is_some_and(|first| first == "serve") {
        println!("{ports}");
        std::thread::park();
        return;
    }
    let only_client = arguments.first().map(String::as_str);
    println!(
        "| scenario | client | instr/call | allocs/call | heap peak per call in round (idle: held per connection), B | process peak KiB | handshakes/round | h2 connections/round | bytes up/round | bytes down/round | cells up/round | cells down/round | hung children retried |"
    );
    println!("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |");
    let only_scenario = arguments.get(1).map(String::as_str);
    for scenario in SCENARIOS {
        if only_scenario.is_some_and(|only| only.split(',').all(|one| one != scenario)) {
            continue;
        }
        if scenario.starts_with("page") && std::env::var_os(PAGE_ENV).is_none() {
            continue;
        }
        for client in CLIENTS.iter().chain(&NAMED_ONLY) {
            let named = only_client.is_some_and(|only| only.split(',').any(|one| one == *client));
            if !named && (only_client.is_some() || NAMED_ONLY.contains(client)) {
                continue;
            }
            if OURS_ONLY.contains(&scenario) && !client.starts_with("anon-rpc") {
                continue;
            }
            row(client, scenario, &ports, &counts);
        }
    }
}
