#![expect(
    clippy::disallowed_types,
    reason = "the servers and the judge share one ledger behind a lock"
)]

use std::{
    collections::{BTreeMap, BTreeSet},
    future::poll_fn,
    io::{self, Read as _, Write as _},
    net::{IpAddr, Ipv4Addr, SocketAddr},
    pin::Pin,
    sync::{Arc, Mutex},
    task::{Context, Poll, ready},
};

use anon_rpc::{
    AnonRpcWorker, ErrorCode, Request, RequestFields, TlsRoots, Value,
    vectors::{Events, NoEvents, Tor, TorError},
};
use channel::mpsc;
use h2::{Reason, RecvStream, server::SendResponse};
use hyper::body::Bytes;
use poll_loop::{
    BoxFuture, ByteStream, Net,
    sim::{Faults, SimListener, World},
};
use rustls::{
    ServerConfig, ServerConnection,
    pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer},
    server::{ClientHello, ResolvesServerCert},
    sign::CertifiedKey,
};
use tokio::io::{AsyncRead, AsyncReadExt as _, AsyncWrite, AsyncWriteExt as _, ReadBuf};

const SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const ORIGINS: u16 = 7;
const PORT_BASE: u16 = 4430;
const SERVER: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1));
const KEYS: [Option<&str>; 3] = [None, Some("k0"), Some("k1")];
const CALLS: u64 = 71;
const LATE_CALLS: u64 = 14;
const LATE_MS: u64 = 5_000;
const START_MS_MAX: u64 = 300;
const BODY_BYTES_MAX: u64 = 40_000;
const BIG_BYTES: u64 = 5 * 1024 * 1024;
const POSTS_PER: u64 = 4;
const CONNECTIONS_MAX: u32 = 256;
const REQUESTS_MAX: u32 = 512;
const HEAD_BYTES_MAX: usize = 16 * 1024;
const READ_BYTES: usize = 16 * 1024;
const CHUNK_BYTES_MAX: u64 = 20_000;
const GAP_MS_MAX: u64 = 3;
const H1_ANSWER_MS: u64 = 50;
const H1_HANDSHAKE_MS: u64 = 500;
const GOAWAY_AFTER: u32 = 3;
const REFUSE_EVERY: u64 = 5;
const RESET_EVERY: u64 = 7;
const H1_ORIGIN: u16 = 4;
const HOSTILE_ORIGIN: u16 = 5;
const STALL_ORIGIN: u16 = 6;
const STALL_HOLD_MS: u64 = 150_000;
const STALL_BOUND_MS: u64 = 65_000;
const HOSTILE_BOUND_MS: u64 = 10_000;
const RUN_MS_MAX: u64 = 200_000;
const HOSTILE_FRAMES: [&[u8]; 4] = [
    &[0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    &[0, 0, 4, 8, 0, 0, 0, 0, 0, 0x7f, 0xff, 0xff, 0xff],
    &[0, 0x40, 0x01, 0, 0, 0, 0, 0, 1],
    &[0, 0, 4, 5, 4, 0, 0, 0, 1, 0, 0, 0, 2],
];
const EMPTY_SETTINGS: &[u8] = &[0, 0, 0, 4, 0, 0, 0, 0, 0];
const CANARIES: &[(&str, &str)] = &[
    ("mux-shared-across-keys", "a connection carried two keys"),
    (
        "mux-waiter-opens-its-own",
        "an origin and key took two connections",
    ),
    (
        "mux-forgets-http1",
        "a late call to an HTTP/1.1 origin waited",
    ),
    ("mux-goaway-fails-unprocessed", "a call failed"),
    ("mux-window-never-returned", "a call never settled"),
    ("mux-stall-unbounded", "a stalled call outlived its bound"),
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class {
    Plain,
    Away,
    Mixed,
    Broken,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Role {
    Normal,
    Http1Only,
    Hostile,
    Stall,
}

#[derive(Clone, Copy, Debug)]
struct Plan {
    class: Class,
    window: u32,
    streams: u32,
    hostile: usize,
}

impl Plan {
    fn role(&self, origin: u16) -> Role {
        match (self.class, origin) {
            (Class::Mixed, H1_ORIGIN) => Role::Http1Only,
            (Class::Broken, HOSTILE_ORIGIN) => Role::Hostile,
            (Class::Broken, STALL_ORIGIN) => Role::Stall,
            _ => Role::Normal,
        }
    }

    fn refuses(&self, id: u64) -> bool {
        self.class == Class::Away && id.is_multiple_of(REFUSE_EVERY)
    }

    fn resets(&self, id: u64) -> bool {
        self.class == Class::Mixed && id % RESET_EVERY == 3
    }
}

#[derive(Debug, Default)]
struct Record {
    origin: u16,
    offered_h2: bool,
    h2: bool,
    keys: BTreeSet<String>,
}

#[derive(Debug, Default)]
struct Ledger {
    records: Vec<Record>,
    seen: BTreeSet<u64>,
    offered: Option<bool>,
}

type Shared = Arc<Mutex<Ledger>>;

#[derive(Debug)]
struct Offers {
    key: Arc<CertifiedKey>,
    ledger: Shared,
}

impl ResolvesServerCert for Offers {
    fn resolve(&self, hello: ClientHello<'_>) -> Option<Arc<CertifiedKey>> {
        let h2 = hello
            .alpn()
            .is_some_and(|mut offered| offered.any(|protocol| protocol == b"h2"));
        self.ledger.lock().unwrap().offered = Some(h2);
        Some(Arc::clone(&self.key))
    }
}

fn server_config(alpn: &[&[u8]], ledger: &Shared) -> Arc<ServerConfig> {
    let leaf = CertificateDer::from(
        include_bytes!("../../../../libs/tls-stream/interop/tests/certs/ed25519-rpc.sim/leaf.der")
            .to_vec(),
    );
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
        include_bytes!(
            "../../../../libs/tls-stream/interop/tests/certs/ed25519-rpc.sim/leaf-key.der"
        )
        .to_vec(),
    ));
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let signer = provider.key_provider.load_private_key(key).unwrap();
    let certified = Arc::new(CertifiedKey::new(vec![leaf], signer));
    let mut config = ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(Offers {
            key: certified,
            ledger: Arc::clone(ledger),
        }));
    config.alpn_protocols = alpn.iter().map(|protocol| protocol.to_vec()).collect();
    Arc::new(config)
}

struct ServerTls {
    conn: ServerConnection,
    stream: Box<dyn ByteStream>,
    out: Vec<u8>,
    sent: usize,
}

fn io_error(error: impl std::fmt::Display) -> io::Error {
    io::Error::other(error.to_string())
}

impl ServerTls {
    fn poll_flush_tls(&mut self, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        // Bound: each turn writes bytes or drains rustls, which holds a bounded buffer.
        loop {
            if self.sent < self.out.len() {
                let written =
                    ready!(self.stream.poll_write(cx, &self.out[self.sent..])).map_err(io_error)?;
                if written == 0 {
                    return Poll::Ready(Err(io::ErrorKind::WriteZero.into()));
                }
                self.sent += written;
                continue;
            }
            self.out.clear();
            self.sent = 0;
            if !self.conn.wants_write() {
                return Poll::Ready(Ok(()));
            }
            self.conn.write_tls(&mut self.out)?;
        }
    }

    fn poll_fill(&mut self, cx: &mut Context<'_>) -> Poll<io::Result<bool>> {
        let mut buffer = vec![0_u8; READ_BYTES];
        let read = ready!(self.stream.poll_read(cx, &mut buffer)).map_err(io_error)?;
        if read == 0 {
            return Poll::Ready(Ok(false));
        }
        let mut fed = &buffer[..read];
        while !fed.is_empty() {
            self.conn.read_tls(&mut fed)?;
            self.conn.process_new_packets().map_err(io_error)?;
        }
        Poll::Ready(Ok(true))
    }

    async fn handshake(&mut self, ledger: &Shared) -> io::Result<bool> {
        let mut offered = None;
        while self.conn.is_handshaking() {
            poll_fn(|cx| self.poll_flush_tls(cx)).await?;
            if !poll_fn(|cx| self.poll_fill(cx)).await? {
                return Err(io::ErrorKind::UnexpectedEof.into());
            }
            offered = offered.or_else(|| ledger.lock().unwrap().offered.take());
        }
        poll_fn(|cx| self.poll_flush_tls(cx)).await?;
        Ok(offered.unwrap_or(false))
    }
}

impl AsyncRead for ServerTls {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let this = self.get_mut();
        // Bound: each turn reads more TLS records from the peer or returns.
        loop {
            match this.conn.reader().read(buf.initialize_unfilled()) {
                Ok(read) => {
                    buf.advance(read);
                    return Poll::Ready(Ok(()));
                }
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {}
                Err(error) => return Poll::Ready(Err(error)),
            }
            if let Poll::Ready(Err(error)) = this.poll_flush_tls(cx) {
                return Poll::Ready(Err(error));
            }
            if !ready!(this.poll_fill(cx))? {
                return Poll::Ready(Ok(()));
            }
        }
    }
}

impl AsyncWrite for ServerTls {
    fn poll_write(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        let this = self.get_mut();
        // Bound: rustls takes bytes once its buffer drains, and each turn drains it.
        loop {
            let taken = this.conn.writer().write(buf)?;
            if taken > 0 || buf.is_empty() {
                let _ = this.poll_flush_tls(cx);
                return Poll::Ready(Ok(taken));
            }
            ready!(this.poll_flush_tls(cx))?;
        }
    }

    fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        self.get_mut().poll_flush_tls(cx)
    }

    fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let this = self.get_mut();
        this.conn.send_close_notify();
        ready!(this.poll_flush_tls(cx))?;
        this.stream.poll_close(cx).map_err(io_error)
    }
}

fn pattern(id: u64, offset: u64, length: u64) -> Vec<u8> {
    (offset..offset + length)
        .map(|at| u8::try_from((id + at) % 251).unwrap())
        .collect()
}

fn draw(net: &dyn Net, bound: u64) -> u64 {
    let mut bytes = [0_u8; 8];
    net.fill_entropy(&mut bytes).unwrap();
    u64::from_le_bytes(bytes) % bound.max(1)
}

async fn sleep(net: &Arc<dyn Net>, ms: u64) {
    let _ = net.sleep_until_ms(net.now_ms() + ms).await;
}

struct Asked {
    key: String,
    id: u64,
    length: u64,
    body: u64,
}

fn asked(path: &str) -> Option<Asked> {
    let mut parts = path.trim_start_matches('/').split('/');
    let key = parts.next()?.to_owned();
    let id = parts.next()?.parse().ok()?;
    let length = parts.next()?.parse().ok()?;
    let body = parts.next()?.parse().ok()?;
    Some(Asked {
        key,
        id,
        length,
        body,
    })
}

struct Server {
    net: Arc<dyn Net>,
    plan: Plan,
    ledger: Shared,
    origin: u16,
}

async fn serve(server: Arc<Server>, listener: SimListener, config: Arc<ServerConfig>) {
    for _ in 0..CONNECTIONS_MAX {
        let Ok(stream) = listener.accept().await else {
            return;
        };
        let (server_task, config) = (Arc::clone(&server), Arc::clone(&config));
        let spawned = server
            .net
            .spawn(Box::pin(connection(server_task, config, stream)));
        spawned.unwrap();
    }
}

async fn connection(server: Arc<Server>, config: Arc<ServerConfig>, stream: Box<dyn ByteStream>) {
    let mut tls = Box::new(ServerTls {
        conn: ServerConnection::new(config).unwrap(),
        stream,
        out: Vec::new(),
        sent: 0,
    });
    if server.plan.role(server.origin) == Role::Http1Only {
        sleep(&server.net, H1_HANDSHAKE_MS).await;
    }
    let Ok(offered_h2) = tls.handshake(&server.ledger).await else {
        return;
    };
    let h2 = tls.conn.alpn_protocol() == Some(b"h2");
    let index = {
        let mut ledger = server.ledger.lock().unwrap();
        ledger.records.push(Record {
            origin: server.origin,
            offered_h2,
            h2,
            keys: BTreeSet::new(),
        });
        ledger.records.len() - 1
    };
    match (server.plan.role(server.origin), h2) {
        (Role::Hostile, _) => hostile(&server, tls).await,
        (role, true) => serve_h2(&server, tls, index, role).await,
        (_, false) => serve_h1(&server, tls, index).await,
    }
}

async fn hostile(server: &Server, mut tls: Box<ServerTls>) {
    let frame = HOSTILE_FRAMES[server.plan.hostile % HOSTILE_FRAMES.len()];
    let mut out = EMPTY_SETTINGS.to_vec();
    out.extend_from_slice(frame);
    if tls.write_all(&out).await.is_err() || tls.flush().await.is_err() {
        return;
    }
    let mut sink = vec![0_u8; READ_BYTES];
    for _ in 0..REQUESTS_MAX {
        if !matches!(tls.read(&mut sink).await, Ok(1..)) {
            return;
        }
    }
}

async fn serve_h2(server: &Arc<Server>, tls: Box<ServerTls>, index: usize, role: Role) {
    let mut builder = h2::server::Builder::new();
    builder
        .initial_window_size(server.plan.window)
        .max_concurrent_streams(server.plan.streams);
    let Ok(mut conn) = builder.handshake::<_, Bytes>(tls).await else {
        return;
    };
    for accepted in 1..=REQUESTS_MAX {
        let Some(Ok((request, respond))) = conn.accept().await else {
            return;
        };
        if role == Role::Stall {
            sleep(&server.net, STALL_HOLD_MS).await;
            return;
        }
        let task = Arc::clone(server);
        let path = request.uri().path().to_owned();
        let body = request.into_body();
        let spawned = server.net.spawn(Box::pin(async move {
            answer(&task, index, &path, body, respond).await;
        }));
        spawned.unwrap();
        if server.plan.class == Class::Away && accepted == GOAWAY_AFTER {
            conn.graceful_shutdown();
        }
    }
}

fn note_key(server: &Server, index: usize, key: &str) -> bool {
    let mut ledger = server.ledger.lock().unwrap();
    ledger.records[index].keys.insert(key.to_owned());
    true
}

fn first_try(server: &Server, id: u64) -> bool {
    server.ledger.lock().unwrap().seen.insert(id)
}

async fn read_h2_body(body: &mut RecvStream, id: u64, expected: u64) -> bool {
    let mut at = 0;
    for _ in 0..REQUESTS_MAX {
        let Some(chunk) = body.data().await else {
            return at == expected;
        };
        let Ok(chunk) = chunk else {
            return false;
        };
        let length = u64::try_from(chunk.len()).unwrap();
        if chunk[..] != pattern(id ^ 0x55, at, length)[..] {
            return false;
        }
        at += length;
        let _ = body.flow_control().release_capacity(chunk.len());
    }
    false
}

async fn answer(
    server: &Arc<Server>,
    index: usize,
    path: &str,
    mut body: RecvStream,
    mut respond: SendResponse<Bytes>,
) {
    let Some(asked) = asked(path) else {
        respond.send_reset(Reason::PROTOCOL_ERROR);
        return;
    };
    note_key(server, index, &asked.key);
    let intact = read_h2_body(&mut body, asked.id, asked.body).await;
    if server.plan.refuses(asked.id) && first_try(server, asked.id) {
        respond.send_reset(Reason::REFUSED_STREAM);
        return;
    }
    let status = if intact { 200 } else { 400 };
    let length = if intact { asked.length } else { 0 };
    let head = hyper::Response::builder().status(status).body(()).unwrap();
    let Ok(mut send) = respond.send_response(head, length == 0) else {
        return;
    };
    let mut at = 0;
    for _ in 0..REQUESTS_MAX * 64 {
        if at == length {
            return;
        }
        if server.plan.resets(asked.id) && at >= length / 2 {
            send.send_reset(Reason::INTERNAL_ERROR);
            return;
        }
        let want = (1 + draw(&*server.net, CHUNK_BYTES_MAX)).min(length - at);
        send.reserve_capacity(usize::try_from(want).unwrap());
        let Some(Ok(granted)) = poll_fn(|cx| send.poll_capacity(cx)).await else {
            return;
        };
        let granted = u64::try_from(granted).unwrap().min(want);
        let chunk = Bytes::from(pattern(asked.id, at, granted));
        at += granted;
        if send.send_data(chunk, at == length).is_err() {
            return;
        }
        sleep(&server.net, draw(&*server.net, GAP_MS_MAX + 1)).await;
    }
}

async fn read_head(tls: &mut Box<ServerTls>, held: &mut Vec<u8>) -> Option<usize> {
    let mut buffer = vec![0_u8; READ_BYTES];
    for _ in 0..REQUESTS_MAX {
        if let Some(end) = held.windows(4).position(|window| window == b"\r\n\r\n") {
            return Some(end + 4);
        }
        if held.len() > HEAD_BYTES_MAX {
            return None;
        }
        let read = tls.read(&mut buffer).await.ok()?;
        if read == 0 {
            return None;
        }
        held.extend_from_slice(&buffer[..read]);
    }
    None
}

async fn serve_h1(server: &Arc<Server>, mut tls: Box<ServerTls>, index: usize) {
    let mut held = Vec::new();
    let mut buffer = vec![0_u8; READ_BYTES];
    for _ in 0..REQUESTS_MAX {
        let Some(end) = read_head(&mut tls, &mut held).await else {
            return;
        };
        let line = String::from_utf8_lossy(&held[..end]).into_owned();
        held.drain(..end);
        let path = line.split(' ').nth(1).unwrap_or_default();
        let Some(asked) = asked(path) else {
            return;
        };
        note_key(server, index, &asked.key);
        let wanted = usize::try_from(asked.body).unwrap();
        while held.len() < wanted {
            let Ok(read @ 1..) = tls.read(&mut buffer).await else {
                return;
            };
            held.extend_from_slice(&buffer[..read]);
        }
        let intact = held[..wanted] == pattern(asked.id ^ 0x55, 0, asked.body)[..];
        held.drain(..wanted);
        sleep(&server.net, H1_ANSWER_MS).await;
        let (status, length) = if intact {
            (200, asked.length)
        } else {
            (400, 0)
        };
        let mut out =
            format!("HTTP/1.1 {status} OK\r\ncontent-length: {length}\r\n\r\n").into_bytes();
        out.extend_from_slice(&pattern(asked.id, 0, length));
        if tls.write_all(&out).await.is_err() || tls.flush().await.is_err() {
            return;
        }
    }
}

struct SimTor {
    net: Arc<dyn Net>,
}

impl Tor for SimTor {
    fn isolated(&self) -> Arc<dyn Tor> {
        Arc::new(SimTor {
            net: Arc::clone(&self.net),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), TorError>> {
        Box::pin(async { Ok(()) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(
        &self,
        _host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, TorError>> {
        let net = Arc::clone(&self.net);
        Box::pin(async move {
            net.connect(SocketAddr::new(SERVER, port))
                .await
                .map_err(|error| TorError::new(ErrorCode::NetworkError, error.to_string()))
        })
    }
}

#[derive(Clone, Debug)]
struct Call {
    id: u64,
    origin: u16,
    key: Option<&'static str>,
    length: u64,
    body: u64,
    start_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Report {
    id: u64,
    answer: Result<bool, ErrorCode>,
    done_ms: u64,
}

fn calls(net: &dyn Net, plan: Plan) -> Vec<Call> {
    let mut calls = Vec::new();
    for id in 0..CALLS + LATE_CALLS {
        let late = id >= CALLS;
        let body = if id % POSTS_PER == 1 {
            1 + draw(net, BODY_BYTES_MAX)
        } else {
            0
        };
        calls.push(Call {
            id,
            origin: if late && plan.class == Class::Mixed {
                H1_ORIGIN
            } else {
                u16::try_from(id % u64::from(ORIGINS)).unwrap()
            },
            key: KEYS[usize::try_from(draw(net, 3)).unwrap()],
            length: draw(net, BODY_BYTES_MAX),
            body,
            start_ms: draw(net, START_MS_MAX) + if late { LATE_MS } else { 0 },
        });
    }
    calls.push(Call {
        id: CALLS + LATE_CALLS,
        origin: 0,
        key: None,
        length: BIG_BYTES,
        body: 0,
        start_ms: 0,
    });
    calls
}

fn request(call: &Call) -> Request {
    let url = format!(
        "https://rpc.sim:{}/{}/{}/{}/{}",
        PORT_BASE + call.origin,
        call.key.unwrap_or("-"),
        call.id,
        call.length,
        call.body
    );
    let request = if call.body == 0 {
        Request::get(url)
    } else {
        Request::post(url).with_body(pattern(call.id ^ 0x55, 0, call.body))
    };
    match call.key {
        None => request,
        Some(key) => request.with_fields(RequestFields(vec![(
            "anonOptions".into(),
            Value::Map(vec![("isolationKey".into(), Value::String(key.into()))]),
        )])),
    }
}

async fn place(worker: Arc<AnonRpcWorker>, net: Arc<dyn Net>, call: Call) -> Report {
    sleep(&net, call.start_ms).await;
    let answer = match worker.fetch(request(&call)).await {
        Ok(response) if response.status() != 200 => Ok(false),
        Ok(response) => match response.into_body().bytes().await {
            Ok(bytes) => Ok(bytes == pattern(call.id, 0, call.length)),
            Err(error) => Err(error.code()),
        },
        Err(error) => Err(error.code()),
    };
    Report {
        id: call.id,
        answer,
        done_ms: net.now_ms(),
    }
}

fn faults(seed: u64) -> Faults {
    match seed % 3 {
        0 => Faults::default(),
        1 => Faults {
            connect_refused_per_mille: 50,
            reset_per_mille: 5,
            delay_ms_max: 0,
        },
        _ => Faults {
            delay_ms_max: 40,
            ..Faults::default()
        },
    }
}

fn clean(seed: u64) -> bool {
    let faults = faults(seed);
    faults.connect_refused_per_mille == 0 && faults.reset_per_mille == 0
}

fn plan(seed: u64, net: &dyn Net) -> Plan {
    let class = [Class::Plain, Class::Away, Class::Mixed, Class::Broken]
        [usize::try_from(seed % 4).unwrap()];
    let narrow = class == Class::Plain;
    Plan {
        class,
        window: if narrow {
            1 + u32::try_from(draw(net, 65_535)).unwrap()
        } else {
            65_535
        },
        streams: if narrow {
            1 + u32::try_from(draw(net, 8)).unwrap()
        } else {
            100
        },
        hostile: usize::try_from(draw(net, 4)).unwrap(),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Outcome {
    verdict: Result<(), String>,
    digest: u64,
}

fn start_servers(world: &World, net: &Arc<dyn Net>, plan: Plan, ledger: &Shared) {
    for origin in 0..ORIGINS {
        let alpn: &[&[u8]] = match plan.role(origin) {
            Role::Http1Only => &[b"http/1.1"],
            _ => &[b"h2", b"http/1.1"],
        };
        let listener = world
            .listen(SocketAddr::new(SERVER, PORT_BASE + origin))
            .unwrap();
        let server = Arc::new(Server {
            net: Arc::clone(net),
            plan,
            ledger: Arc::clone(ledger),
            origin,
        });
        let config = server_config(alpn, ledger);
        net.spawn(Box::pin(serve(server, listener, config)))
            .unwrap();
    }
}

fn run(seed: u64, canary: Option<&str>) -> Outcome {
    let world = World::new(seed);
    world.set_faults(faults(seed));
    anon_rpc::sim::arm(canary);
    let net = world.net();
    let ledger = Shared::default();
    let plan = plan(seed, &*net);
    start_servers(&world, &net, plan, &ledger);
    let roots = TlsRoots::from_der_roots(include_bytes!(
        "../../../../libs/tls-stream/interop/tests/certs/ed25519-rpc.sim/root.der"
    ))
    .unwrap();
    let tor = Arc::new(SimTor {
        net: Arc::clone(&net),
    });
    let worker = Arc::new(AnonRpcWorker::for_tests(
        tor,
        Some(Arc::clone(&net)),
        Some(&roots),
    ));
    let calls = calls(&*net, plan);
    let (reports, mut from_calls) = mpsc::channel(256);
    for call in calls.clone() {
        let (worker, task_net, mut reports) =
            (Arc::clone(&worker), Arc::clone(&net), reports.clone());
        net.spawn(Box::pin(async move {
            let report = place(worker, task_net, call).await;
            let _ = reports.send(report).await;
        }))
        .unwrap();
    }
    drop(reports);
    let deadline = Arc::clone(&net);
    let expected = calls.len();
    let finished = world.block_on(async move {
        let mut timer = deadline.sleep_until_ms(RUN_MS_MAX);
        let mut got = Vec::new();
        poll_fn(|cx| {
            while let Poll::Ready(Some(report)) = from_calls.poll_recv(cx) {
                got.push(report);
            }
            if got.len() == expected || timer.as_mut().poll(cx).is_ready() {
                return Poll::Ready(());
            }
            Poll::Pending
        })
        .await;
        got
    });
    let verdict = match finished {
        Ok(reports) => judge(seed, plan, &calls, &reports, &ledger.lock().unwrap()),
        Err(error) => Err(format!("the world failed: {error}")),
    };
    drop(worker);
    Outcome {
        verdict,
        digest: world.digest(),
    }
}

fn judge(
    seed: u64,
    plan: Plan,
    calls: &[Call],
    reports: &[Report],
    ledger: &Ledger,
) -> Result<(), String> {
    let by_id: BTreeMap<u64, &Report> = reports.iter().map(|report| (report.id, report)).collect();
    for call in calls {
        let Some(report) = by_id.get(&call.id) else {
            return Err(format!("a call never settled: {call:?}"));
        };
        let shared = calls.iter().any(|other| {
            other.id != call.id && other.origin == call.origin && other.key == call.key
        });
        judge_call(seed, plan, call, report, shared)?;
    }
    for record in &ledger.records {
        if record.keys.len() > 1 {
            return Err(format!("a connection carried two keys: {record:?}"));
        }
        if !record.offered_h2 {
            return Err(format!("a connection offered no h2: {record:?}"));
        }
    }
    if clean(seed) {
        judge_connections(plan, ledger)?;
    }
    Ok(())
}

fn judge_call(
    seed: u64,
    plan: Plan,
    call: &Call,
    report: &Report,
    shared: bool,
) -> Result<(), String> {
    if report.answer == Ok(false) {
        return Err(format!("a body differed: {call:?}"));
    }
    let waited = report.done_ms.saturating_sub(call.start_ms) >= 2 * H1_HANDSHAKE_MS;
    match plan.role(call.origin) {
        Role::Http1Only if clean(seed) && call.start_ms >= LATE_MS && waited => Err(format!(
            "a late call to an HTTP/1.1 origin waited: {call:?} {report:?}"
        )),
        Role::Stall if shared && report.done_ms > STALL_BOUND_MS => Err(format!(
            "a stalled call outlived its bound: {call:?} {report:?}"
        )),
        Role::Hostile if report.done_ms > call.start_ms + HOSTILE_BOUND_MS => Err(format!(
            "a hostile server's call outlived its bound: {report:?}"
        )),
        Role::Stall | Role::Hostile if report.answer.is_ok() => {
            Err(format!("a broken server answered: {report:?}"))
        }
        Role::Normal | Role::Http1Only
            if clean(seed) && report.answer.is_err() && !plan.resets(call.id) =>
        {
            Err(format!("a call failed: {call:?} {report:?}"))
        }
        _ => Ok(()),
    }
}

fn judge_connections(plan: Plan, ledger: &Ledger) -> Result<(), String> {
    let mut counts: BTreeMap<(u16, &str), u32> = BTreeMap::new();
    for record in &ledger.records {
        let Some(key) = record.keys.first() else {
            continue;
        };
        *counts.entry((record.origin, key.as_str())).or_default() += 1;
        if plan.role(record.origin) == Role::Normal && !record.h2 {
            return Err(format!(
                "an h2 server was reached over HTTP/1.1: {record:?}"
            ));
        }
    }
    for ((origin, key), connections) in counts {
        if plan.role(origin) == Role::Normal && plan.class != Class::Away && connections > 1 {
            return Err(format!(
                "an origin and key took two connections: origin {origin}, key {key}, {connections}"
            ));
        }
    }
    Ok(())
}

fn run_set(canary: Option<&str>) -> Vec<(u64, Outcome)> {
    SEEDS
        .iter()
        .map(|&seed| (seed, run(seed, canary)))
        .collect()
}

#[test]
fn http2_seeds_pass_and_replay() {
    let first = run_set(None);
    let again = run_set(None);
    assert_eq!(first, again, "a seed replayed differently");
    for (seed, outcome) in &first {
        println!("seed {seed}: {:?}", outcome.verdict);
    }
    let failed: Vec<_> = first
        .iter()
        .filter(|(_, outcome)| outcome.verdict.is_err())
        .collect();
    assert!(failed.is_empty(), "{failed:#?}");
}

#[test]
fn http2_seeds_catch_every_canary() {
    for (canary, reason) in CANARIES {
        let failures: Vec<String> = run_set(Some(canary))
            .into_iter()
            .filter_map(|(seed, outcome)| {
                outcome
                    .verdict
                    .err()
                    .map(|why| format!("seed {seed}: {why}"))
            })
            .collect();
        let targeted = failures.iter().filter(|why| why.contains(reason)).count();
        println!(
            "canary {canary}: {} seeds failed, {targeted} by \"{reason}\"",
            failures.len()
        );
        assert!(
            targeted > 0,
            "canary {canary} was not caught by \"{reason}\": {failures:#?}"
        );
    }
}

#[test]
fn the_canaries_are_known() {
    for (canary, _) in CANARIES {
        assert!(anon_rpc::sim::is_known(canary), "{canary}");
    }
}
