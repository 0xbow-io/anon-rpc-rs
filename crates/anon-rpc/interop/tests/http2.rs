#![expect(
    clippy::disallowed_types,
    reason = "the servers and the judge share one ledger behind a lock"
)]

use std::{
    collections::{BTreeMap, BTreeSet},
    future::{Future, poll_fn},
    io::{self, Read as _, Write as _},
    net::{IpAddr, Ipv4Addr, SocketAddr},
    pin::Pin,
    sync::{Arc, Mutex},
    task::{Context, Poll, ready},
};

use anon_rpc::{
    AnonRpcWorker, Body, ErrorCode, Request, RequestFields, Stream, TlsRoots, Value,
    vectors::{Events, Name, Network, NetworkError, NoEvents},
};
use channel::mpsc;
use h2::{Reason, RecvStream, server::SendResponse};
use http1::sim::{GzipShape, gzip_peer, stored_gzip};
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
const LONE_ORIGIN: u16 = 7;
const PAIR_ORIGIN: u16 = 8;
const AFTER_ORIGIN: u16 = 9;
const MEMORY_ORIGIN: u16 = 10;
const LEAD_ORIGIN: u16 = 11;
const QUEUE_ORIGIN: u16 = 12;
const FAIL_ORIGIN: u16 = 13;
const CUT_ORIGIN: u16 = 14;
const SLOW_ORIGIN: u16 = 15;
const CLOSE_ORIGIN: u16 = 16;
const UPLOAD_ORIGIN: u16 = 17;
const PAD_ORIGIN: u16 = 18;
const MUTE_ORIGIN: u16 = 19;
const GZIP_CALLS: u64 = 10;
const GZIP_CLOSE_CALLS: u64 = 3;
const GZIP_STORED_BYTES: usize = 1 << 20;
const GZIP_SHAPES: usize = 5;
const PAD_DATA_BYTES: usize = 64;
const PAD_BYTES: usize = 255;
const PAD_FRAME_BYTES: usize = 1 + PAD_DATA_BYTES + PAD_BYTES;
const PAD_DATA_MAX: u64 = 512 * 1024;
const PAD_WINDOW_BYTES: u64 = 128 * 1024;
const PAD_CANCEL_MS: u64 = 3_000;
const PAD_READ_MS: u64 = 8_000;
const MUTE_AFTER_MS: u64 = 1_500;
const MUTE_LATE_MS: u64 = 3_000;
const MUTE_TRICKLE_MS: u64 = 500;
const MUTE_HOLD_MS: u64 = 150_000;
const MUTE_BOUND_MS: u64 = 65_000;
const SHUT_ORIGIN: u16 = 20;
const GROUP_ORIGIN: u16 = 21;
const ALONE_ORIGIN: u16 = 22;
const PING_ORIGIN: u16 = 23;
const QUIET_ORIGIN: u16 = 24;
const FULL_ORIGIN: u16 = 25;
const GZIP_ORIGIN: u16 = 26;
const GZIP_CLOSE_ORIGIN: u16 = 27;
const SERVERS: u16 = 28;
const LOSSY_ORIGIN: u16 = 28;
const LOSSY_CALLS: u64 = 3;
const LOST_KIND: &str = "CircuitCollapse";
const PING_CANCEL_MS: u64 = 20_000;
const PING_LATE_MS: u64 = 28_000;
const QUIET_CANCEL_MS: u64 = 10_000;
const QUIET_LATE_MS: u64 = 22_000;
const QUIET_NEXT_MS: u64 = 22_500;
const PING_JOIN_BOUND_MS: u64 = 2_000;
const FULL_LATE_MS: u64 = 5_000;
const FULL_CANCEL_MS: u64 = 25_000;
const FULL_BOUND_MS: u64 = 18_000;
const CROWD_BASE: u16 = 100;
const CROWD_ORIGINS: u16 = 64;
const CROWD_PAIR_MS: u64 = 10;
const CROWD_EVERY: u64 = 6;
const GROUP_AGAIN_MS: u64 = 1_000;
const GROUP_LAST_MS: u64 = 2_000;
const SHUT_IDLE_MS: u64 = 100;
const SHUT_AGAIN_MS: u64 = 1_500;
const SHUT_BODY_BYTES: u64 = 1_000;
const UPLOAD_BYTES: u64 = 2 * 1024 * 1024;
const UPLOAD_CANCEL_START_MS: u64 = 300;
const UPLOAD_CANCEL_MS: u64 = 20;
const DROPPED_ARRIVAL_MS_MAX: u64 = 200;
const CLOSE_BYTES: u64 = 300_000;
const CLOSE_READ_MS: u64 = 500;
const SLOW_BYTES: u64 = 2 * 1024 * 1024;
const SLOW_READERS: usize = 4;
const SLOW_READ_MS: u64 = 8_000;
const SLOW_PARTNER_MS: u64 = 1_500;
const CUT_SMALL_BYTES: u64 = 40_000;
const CUT_LARGE_BYTES: u64 = 1_000_000;
const CUT_WAITS_MAX: u32 = 10_000;
const LEAD_HOLD_MS: u64 = 20_000;
const LEAD_CANCEL_MS: u64 = 400;
const LEAD_PARTNER_HOLD_MS: u64 = 300;
const LEAD_BODY_BYTES: u64 = 2 * 1024 * 1024;
const QUEUE_HOLD_MS: u64 = 3_000;
const QUEUE_CANCEL_START_MS: u64 = 1_000;
const QUEUE_CANCEL_MS: u64 = 500;
const CANCEL_EVERY: u64 = 8;
const CANCEL_MS_MAX: u64 = 1_500;
const SHUTDOWN_MS: u64 = 2_500;
const SHUTDOWN_SETTLE_MS: u64 = 500;
const NOX_SPARES: usize = 6;
const WRITE_BYTES_MIN: u64 = 512;
const WRITE_BYTES_SPREAD: u64 = 3_584;
const WRITE_PAUSE_MS: u64 = 1;
const MEMORY_AGAIN_MS: u64 = 4_000;
const AFTER_MS: u64 = 1_000;
const AFTER_HOLD_MS: u64 = 3_000;
const TOR_OPEN_MS: u64 = 50;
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
const JOIN_WINDOW_MS: u64 = 1_000;
const HOSTILE_BOUND_MS: u64 = 10_000;
const RUN_MS_MAX: u64 = 200_000;
const HEAVY_DEFERRALS_PER_MILLE: u16 = 300;
const HOSTILE_FRAMES: [&[u8]; 4] = [
    &[0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    &[0, 0, 4, 8, 0, 0, 0, 0, 0, 0x7f, 0xff, 0xff, 0xff],
    &[0, 0x40, 0x01, 0, 0, 0, 0, 0, 1],
    &[0, 0, 4, 5, 4, 0, 0, 0, 1, 0, 0, 0, 2],
];
const EMPTY_SETTINGS: &[u8] = &[0, 0, 0, 4, 0, 0, 0, 0, 0];
const TWO_STREAMS_SETTINGS: &[u8] = &[0, 0, 6, 4, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2];
const CANARIES: &[(&str, &str)] = &[
    (
        "gzip-asked-over-caller-coding",
        "Accept-Encoding went out over the caller's",
    ),
    (
        "gzip-keeps-length",
        "a decoded gzip response kept its length or coding",
    ),
    (
        "gzip-truncated-ends-clean",
        "a truncated gzip body ended clean",
    ),
    ("gzip-bomb-unbounded", "a gzip bomb decoded"),
    ("mux-shared-across-keys", "a connection carried two keys"),
    (
        "mux-waiter-opens-its-own",
        "two calls that arrived together",
    ),
    ("mux-leaves-a-waiter", "two calls that arrived together"),
    ("mux-lone-offers-h2", "a lone call offered h2"),
    (
        "mux-forgets-http1",
        "an origin that chose HTTP/1.1 was offered h2 again",
    ),
    (
        "mux-forgets-grouped",
        "a lone call to an origin that chose h2 before offered HTTP/1.1 alone",
    ),
    (
        "mux-remembers-a-lone-connection",
        "a lone call to an origin whose last connection carried one lone call offered h2",
    ),
    (
        "mux-grouped-after-http1",
        "an origin that chose HTTP/1.1 was offered h2 again",
    ),
    ("mux-goaway-fails-unprocessed", "a call failed"),
    ("mux-window-never-returned", "a call never settled"),
    ("mux-stall-unbounded", "a stalled call outlived its bound"),
    (
        "mux-resends-written",
        "a server processed one request twice",
    ),
    ("mux-drops-a-received-body", "a call failed"),
    (
        "mux-stall-invites-a-resend",
        "a call that reached a server invited a resend",
    ),
    ("shelf-skips-the-probe", "a call failed"),
    (
        "mux-unwritable-takes-calls",
        "a call outlived a connection that could not write",
    ),
    (
        "mux-encodes-behind-a-call",
        "a dropped call's request left long after it was dropped",
    ),
    (
        "mux-failed-body-reads-complete",
        "a short body read as complete",
    ),
    (
        "mux-dies-with-its-leader",
        "a call failed when its leader was dropped",
    ),
    (
        "mux-sends-a-dropped-call",
        "a cancelled call reached the server",
    ),
    ("mux-joins-a-quiet-connection", "a call joined a connection"),
    (
        "mux-holds-calls-behind-a-ping",
        "a call joined a connection",
    ),
    (
        "mux-holds-calls-on-a-full-connection",
        "a call waited for a stream on a connection quiet for 15 s",
    ),
    (
        "shelf-ways-cross-keys",
        "two calls on one key took no shared connection while another key's handshakes were under way",
    ),
    ("mux-body-ends-before-its-end", "a call failed"),
    (
        "mux-sends-three-times",
        "a call reached a server three times",
    ),
    (
        "mux-waiters-share-a-failure",
        "a waiting call failed with its leader",
    ),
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
    shutdown: bool,
    crowd: bool,
}

impl Plan {
    fn role(&self, origin: u16) -> Role {
        match (self.class, origin) {
            (Class::Mixed, H1_ORIGIN) | (_, MEMORY_ORIGIN | SHUT_ORIGIN) => Role::Http1Only,
            (Class::Broken, HOSTILE_ORIGIN) => Role::Hostile,
            (Class::Broken, STALL_ORIGIN) => Role::Stall,
            _ => Role::Normal,
        }
    }

    fn refuses(&self, id: u64) -> u32 {
        match (self.class, id % (2 * REFUSE_EVERY)) {
            (Class::Away, 0) => 2,
            (Class::Away, tail) if tail == REFUSE_EVERY => 1,
            _ => 0,
        }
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
    at_ms: u64,
    keys: BTreeSet<String>,
    ids: BTreeSet<u64>,
}

#[derive(Debug, Default)]
struct Ledger {
    records: Vec<Record>,
    tries: BTreeMap<u64, u32>,
    arrived_ms: BTreeMap<u64, u64>,
    processed: BTreeMap<u64, u32>,
    padded: u64,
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
    hold_ms: u64,
}

fn asked(path: &str) -> Option<Asked> {
    let mut parts = path.trim_start_matches('/').split('/');
    let key = parts.next()?.to_owned();
    let id = parts.next()?.parse().ok()?;
    let length = parts.next()?.parse().ok()?;
    let body = parts.next()?.parse().ok()?;
    let hold_ms = parts.next()?.parse().ok()?;
    Some(Asked {
        key,
        id,
        length,
        body,
        hold_ms,
    })
}

struct Server {
    net: Arc<dyn Net>,
    plan: Plan,
    ledger: Shared,
    origin: u16,
}

async fn serve(server: Arc<Server>, listener: SimListener, config: Arc<ServerConfig>) {
    let refusing = server_config(&[b"http/1.1"], &server.ledger);
    for accepted in 0..CONNECTIONS_MAX {
        let Ok(stream) = listener.accept().await else {
            return;
        };
        if server.origin == FAIL_ORIGIN && accepted == 0 {
            drop(stream);
            continue;
        }
        let config = if server.origin == GROUP_ORIGIN && accepted > 0 {
            &refusing
        } else {
            &config
        };
        let (server_task, config) = (Arc::clone(&server), Arc::clone(config));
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
            at_ms: server.net.now_ms(),
            keys: BTreeSet::new(),
            ids: BTreeSet::new(),
        });
        ledger.records.len() - 1
    };
    match (server.plan.role(server.origin), h2) {
        (Role::Hostile, _) => hostile(&server, tls).await,
        (_, true) if server.origin == PAD_ORIGIN => pad(&server, tls).await,
        (_, true) if server.origin == MUTE_ORIGIN && first_of(&server, index) => {
            mute(&server, tls, index).await;
        }
        (_, true)
            if matches!(server.origin, PING_ORIGIN | QUIET_ORIGIN | FULL_ORIGIN)
                && first_of(&server, index) =>
        {
            hush(&server, tls).await;
        }
        (_, true) if server.origin == LOSSY_ORIGIN => lose(&server, tls, index).await,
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

fn first_of(server: &Server, index: usize) -> bool {
    let ledger = server.ledger.lock().unwrap();
    !ledger.records[..index]
        .iter()
        .any(|record| record.origin == server.origin)
}

fn pad_frames(stream_window: &mut i64, connection_window: &mut i64, sent: &mut u64) -> Vec<u8> {
    let mut out = Vec::new();
    let frame = i64::try_from(PAD_FRAME_BYTES).unwrap();
    for _ in 0..REQUESTS_MAX * 64 {
        if *stream_window < frame || *connection_window < frame || *sent >= PAD_DATA_MAX {
            break;
        }
        let length = u32::try_from(PAD_FRAME_BYTES).unwrap().to_be_bytes();
        out.extend_from_slice(&[length[1], length[2], length[3], 0x0, 0x8, 0, 0, 0, 1]);
        out.push(u8::try_from(PAD_BYTES).unwrap());
        out.extend_from_slice(&[b'p'; PAD_DATA_BYTES]);
        out.extend_from_slice(&[0; PAD_BYTES]);
        *stream_window -= frame;
        *connection_window -= frame;
        *sent += PAD_DATA_BYTES as u64;
    }
    out
}

fn pad_credits(input: &mut Vec<u8>, windows: (&mut i64, &mut i64)) -> bool {
    let (stream_window, connection_window) = windows;
    for _ in 0..REQUESTS_MAX * 64 {
        let Some(header) = input.get(..9) else {
            return true;
        };
        let length =
            usize::from(header[0]) << 16 | usize::from(header[1]) << 8 | usize::from(header[2]);
        let (kind, stream) = (
            header[3],
            u32::from_be_bytes([header[5], header[6], header[7], header[8]]),
        );
        let Some(payload) = input.get(9..9 + length) else {
            return true;
        };
        if kind == 0x3 && stream == 1 {
            return false;
        }
        if kind == 0x8 && payload.len() == 4 {
            let increment =
                i64::from(u32::from_be_bytes(payload.try_into().unwrap()) & 0x7fff_ffff);
            match stream {
                0 => *connection_window += increment,
                1 => *stream_window += increment,
                _ => {}
            }
        }
        input.drain(..9 + length);
    }
    true
}

async fn pad(server: &Server, mut tls: Box<ServerTls>) {
    let mut out = EMPTY_SETTINGS.to_vec();
    out.extend_from_slice(&[0, 0, 1, 0x1, 0x4, 0, 0, 0, 1, 0x88]);
    let (mut stream_window, mut connection_window) =
        (i64::try_from(PAD_WINDOW_BYTES).unwrap(), 65_535);
    let mut sent = 0;
    let mut input = Vec::new();
    let mut preface = 24;
    let mut buffer = vec![0_u8; READ_BYTES];
    for _ in 0..REQUESTS_MAX * 64 {
        out.extend(pad_frames(
            &mut stream_window,
            &mut connection_window,
            &mut sent,
        ));
        if tls.write_all(&out).await.is_err() || tls.flush().await.is_err() {
            break;
        }
        out.clear();
        if sent >= PAD_DATA_MAX {
            break;
        }
        let Ok(read @ 1..) = tls.read(&mut buffer).await else {
            break;
        };
        let skipped = preface.min(read);
        preface -= skipped;
        input.extend_from_slice(&buffer[skipped..read]);
        if !pad_credits(&mut input, (&mut stream_window, &mut connection_window)) {
            break;
        }
    }
    let mut ledger = server.ledger.lock().unwrap();
    ledger.padded = ledger.padded.max(sent);
}

async fn mute(server: &Arc<Server>, tls: Box<ServerTls>, index: usize) {
    let Ok(mut conn) = h2::server::Builder::new().handshake::<_, Bytes>(tls).await else {
        return;
    };
    if let Some(mut pinger) = conn.ping_pong() {
        let net = Arc::clone(&server.net);
        let spawned = server.net.spawn(Box::pin(async move {
            sleep(&net, MUTE_AFTER_MS + MUTE_TRICKLE_MS).await;
            let _ = pinger.ping(h2::Ping::opaque()).await;
        }));
        spawned.unwrap();
    }
    for accepted in 1..=REQUESTS_MAX {
        let Some(Ok((request, mut respond))) = conn.accept().await else {
            return;
        };
        if let Some(asked) = asked(request.uri().path()) {
            note(server, index, &asked);
            heard(server, asked.id);
            arrive(server, asked.id);
        }
        let net = Arc::clone(&server.net);
        let spawned = server.net.spawn(Box::pin(async move {
            if accepted == 1 {
                sleep(&net, MUTE_HOLD_MS).await;
                drop(respond);
                return;
            }
            let head = hyper::Response::builder().status(200).body(()).unwrap();
            let Ok(mut send) = respond.send_response(head, false) else {
                return;
            };
            for _ in 0..MUTE_HOLD_MS / MUTE_TRICKLE_MS {
                sleep(&net, MUTE_TRICKLE_MS).await;
                if send
                    .send_data(Bytes::from_static(b"trickle"), false)
                    .is_err()
                {
                    return;
                }
            }
        }));
        spawned.unwrap();
    }
}

async fn lose(server: &Server, tls: Box<ServerTls>, index: usize) {
    let Ok(mut conn) = h2_builder(server).handshake::<_, Bytes>(tls).await else {
        return;
    };
    if let Some(Ok((request, _))) = conn.accept().await
        && let Some(asked) = asked(request.uri().path())
    {
        note(server, index, &asked);
        arrive(server, asked.id);
    }
}

async fn hush(server: &Server, mut tls: Box<ServerTls>) {
    let settings = if server.origin == FULL_ORIGIN {
        TWO_STREAMS_SETTINGS
    } else {
        EMPTY_SETTINGS
    };
    if tls.write_all(settings).await.is_err() || tls.flush().await.is_err() {
        return;
    }
    sleep(&server.net, MUTE_HOLD_MS).await;
}

fn h2_builder(server: &Server) -> h2::server::Builder {
    let mut builder = h2::server::Builder::new();
    builder
        .initial_window_size(if server.origin == UPLOAD_ORIGIN {
            u32::try_from(UPLOAD_BYTES).unwrap()
        } else {
            server.plan.window
        })
        .initial_connection_window_size(if server.origin == UPLOAD_ORIGIN {
            u32::try_from(UPLOAD_BYTES).unwrap()
        } else {
            65_535
        })
        .max_concurrent_streams(if server.origin == QUEUE_ORIGIN {
            1
        } else {
            server.plan.streams
        });
    builder
}

async fn serve_h2(server: &Arc<Server>, tls: Box<ServerTls>, index: usize, role: Role) {
    let Ok(mut conn) = h2_builder(server).handshake::<_, Bytes>(tls).await else {
        return;
    };
    for accepted in 1..=REQUESTS_MAX {
        let Some(Ok((request, respond))) = conn.accept().await else {
            let _ = poll_fn(|cx| conn.poll_closed(cx)).await;
            return;
        };
        if let Some(asked) = asked(request.uri().path()) {
            heard(server, asked.id);
        }
        if role == Role::Stall {
            if let Some(asked) = asked(request.uri().path()) {
                note(server, index, &asked);
                arrive(server, asked.id);
            }
            sleep(&server.net, STALL_HOLD_MS).await;
            return;
        }
        let path = request.uri().path().to_owned();
        if let Some(gzip) = gzip_asked(&path) {
            if let Some(cut) = spawn_gzip(server, gzip, request.headers(), respond) {
                drive_until_cut(server, &mut conn, &cut).await;
                return;
            }
            continue;
        }
        let task = Arc::clone(server);
        let body = request.into_body();
        let spawned = server.net.spawn(Box::pin(async move {
            answer(&task, index, &path, body, respond).await;
        }));
        spawned.unwrap();
        if server.plan.class == Class::Away
            && accepted == GOAWAY_AFTER
            && !matches!(server.origin, GZIP_ORIGIN | GZIP_CLOSE_ORIGIN)
        {
            conn.graceful_shutdown();
        }
        let closes_at = if server.origin == ALONE_ORIGIN && !first_of(server, index) {
            1
        } else {
            2
        };
        let closing = matches!(server.origin, CLOSE_ORIGIN | GROUP_ORIGIN | ALONE_ORIGIN);
        if closing && accepted == closes_at {
            conn.graceful_shutdown();
            let _ = poll_fn(|cx| conn.poll_closed(cx)).await;
            return;
        }
        if server.origin == CUT_ORIGIN && accepted == 2 {
            cut_after_one(server, index).await;
            return;
        }
    }
}

fn spawn_gzip(
    server: &Arc<Server>,
    gzip: GzipAsked,
    headers: &hyper::HeaderMap,
    respond: SendResponse<Bytes>,
) -> Option<Arc<Mutex<bool>>> {
    let coding = headers
        .get("accept-encoding")
        .map(|value| value.as_bytes().to_vec());
    let cut = Arc::new(Mutex::new(false));
    let (task, closes, flag) = (
        Arc::clone(server),
        gzip.end == GzipEnd::Close,
        Arc::clone(&cut),
    );
    let spawned = server.net.spawn(Box::pin(async move {
        answer_gzip(&task, gzip, coding, respond, &flag).await;
    }));
    spawned.unwrap();
    closes.then_some(cut)
}

async fn drive_until_cut(
    server: &Server,
    conn: &mut h2::server::Connection<Box<ServerTls>, Bytes>,
    cut: &Mutex<bool>,
) {
    for _ in 0..CUT_WAITS_MAX {
        if *cut.lock().unwrap() {
            return;
        }
        let mut tick = server.net.sleep_until_ms(server.net.now_ms() + 1);
        let closed = poll_fn(|cx| {
            if conn.poll_closed(cx).is_ready() {
                return Poll::Ready(true);
            }
            tick.as_mut().poll(cx).map(|_| false)
        })
        .await;
        if closed {
            return;
        }
    }
}

async fn answer_gzip(
    server: &Server,
    gzip: GzipAsked,
    coding: Option<Vec<u8>>,
    respond: SendResponse<Bytes>,
    cut: &Mutex<bool>,
) {
    let offers = coding
        .as_deref()
        .is_some_and(|coding| coding.windows(4).any(|window| window == b"gzip"));
    let (payload, wire) = gzip.peer;
    let body = if offers { wire } else { payload };
    let mut head = hyper::Response::builder().status(200);
    if let Some(coding) = &coding {
        head = head.header("x-seen-accept-encoding", coding.as_slice());
    }
    if offers {
        head = head.header("content-encoding", "gzip");
    }
    if gzip.sized {
        head = head.header("content-length", body.len());
    }
    let mut respond = respond;
    let Ok(mut send) = respond.send_response(head.body(()).unwrap(), body.is_empty()) else {
        return;
    };
    let stop = match gzip.end {
        GzipEnd::Whole => body.len(),
        GzipEnd::Reset | GzipEnd::Close => body.len() / 2,
    };
    let mut at = 0;
    for _ in 0..REQUESTS_MAX * 64 {
        if at == stop {
            break;
        }
        let want = usize::try_from(1 + draw(&*server.net, CHUNK_BYTES_MAX))
            .unwrap()
            .min(stop - at);
        send.reserve_capacity(want);
        let Some(Ok(granted)) = poll_fn(|cx| send.poll_capacity(cx)).await else {
            return;
        };
        let granted = granted.min(want);
        let chunk = Bytes::copy_from_slice(&body[at..at + granted]);
        at += granted;
        let last = at == body.len() && gzip.end == GzipEnd::Whole;
        if send.send_data(chunk, last).is_err() {
            return;
        }
        sleep(&server.net, draw(&*server.net, GAP_MS_MAX + 1)).await;
    }
    match gzip.end {
        GzipEnd::Whole => {}
        GzipEnd::Reset => send.send_reset(Reason::INTERNAL_ERROR),
        GzipEnd::Close => {
            sleep(&server.net, GAP_MS_MAX + 2).await;
            *cut.lock().unwrap() = true;
            sleep(&server.net, SHUTDOWN_MS).await;
        }
    }
}

async fn cut_after_one(server: &Server, index: usize) {
    for _ in 0..CUT_WAITS_MAX {
        let processed = {
            let ledger = server.ledger.lock().unwrap();
            ledger.records[index]
                .ids
                .iter()
                .any(|id| ledger.processed.contains_key(id))
        };
        if processed {
            return;
        }
        sleep(&server.net, 1).await;
    }
}

fn note(server: &Server, index: usize, asked: &Asked) {
    let mut ledger = server.ledger.lock().unwrap();
    let record = &mut ledger.records[index];
    record.keys.insert(asked.key.clone());
    record.ids.insert(asked.id);
}

fn process(server: &Server, id: u64) {
    *server
        .ledger
        .lock()
        .unwrap()
        .processed
        .entry(id)
        .or_default() += 1;
}

fn heard(server: &Server, id: u64) {
    let now_ms = server.net.now_ms();
    let mut ledger = server.ledger.lock().unwrap();
    ledger.arrived_ms.entry(id).or_insert(now_ms);
}

fn arrive(server: &Server, id: u64) -> u32 {
    let mut ledger = server.ledger.lock().unwrap();
    let tries = ledger.tries.entry(id).or_default();
    *tries += 1;
    *tries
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
    note(server, index, &asked);
    let intact = read_h2_body(&mut body, asked.id, asked.body).await;
    if arrive(server, asked.id) <= server.plan.refuses(asked.id) {
        respond.send_reset(Reason::REFUSED_STREAM);
        return;
    }
    if intact {
        process(server, asked.id);
    }
    sleep(&server.net, asked.hold_ms).await;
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

async fn read_sized(tls: &mut Box<ServerTls>, held: &mut Vec<u8>, body: u64) -> Option<Vec<u8>> {
    let wanted = usize::try_from(body).unwrap();
    let mut buffer = vec![0_u8; READ_BYTES];
    for _ in 0..REQUESTS_MAX * 64 {
        if held.len() >= wanted {
            return Some(held.drain(..wanted).collect());
        }
        let Ok(read @ 1..) = tls.read(&mut buffer).await else {
            return None;
        };
        held.extend_from_slice(&buffer[..read]);
    }
    None
}

fn dechunk(held: &[u8]) -> Option<(Vec<u8>, usize)> {
    let mut body = Vec::new();
    let mut at = 0;
    for _ in 0..REQUESTS_MAX * 64 {
        let line_end = at
            + held
                .get(at..)?
                .windows(2)
                .position(|pair| pair == b"\r\n")?;
        let size =
            usize::from_str_radix(std::str::from_utf8(&held[at..line_end]).ok()?, 16).ok()?;
        let data = line_end + 2;
        let after = data + size + 2;
        if held.len() < after {
            return None;
        }
        body.extend_from_slice(&held[data..data + size]);
        at = after;
        if size == 0 {
            return Some((body, at));
        }
    }
    None
}

async fn read_chunked(tls: &mut Box<ServerTls>, held: &mut Vec<u8>) -> Option<Vec<u8>> {
    let mut buffer = vec![0_u8; READ_BYTES];
    for _ in 0..REQUESTS_MAX * 64 {
        if let Some((body, used)) = dechunk(held) {
            held.drain(..used);
            return Some(body);
        }
        let Ok(read @ 1..) = tls.read(&mut buffer).await else {
            return None;
        };
        held.extend_from_slice(&buffer[..read]);
    }
    None
}

async fn serve_h1(server: &Arc<Server>, mut tls: Box<ServerTls>, index: usize) {
    let mut held = Vec::new();
    for _ in 0..REQUESTS_MAX {
        let Some(end) = read_head(&mut tls, &mut held).await else {
            return;
        };
        let line = String::from_utf8_lossy(&held[..end]).into_owned();
        held.drain(..end);
        let path = line.split(' ').nth(1).unwrap_or_default();
        if let Some(gzip) = gzip_asked(path) {
            if answer_gzip_h1(server, &mut tls, gzip, &line).await {
                continue;
            }
            return;
        }
        let Some(asked) = asked(path) else {
            return;
        };
        note(server, index, &asked);
        heard(server, asked.id);
        arrive(server, asked.id);
        if server.plan.role(server.origin) == Role::Stall {
            sleep(&server.net, STALL_HOLD_MS).await;
            return;
        }
        let chunked = line
            .to_ascii_lowercase()
            .contains("transfer-encoding: chunked");
        let body = if chunked {
            read_chunked(&mut tls, &mut held).await
        } else {
            read_sized(&mut tls, &mut held, asked.body).await
        };
        let Some(body) = body else {
            return;
        };
        let intact = body == pattern(asked.id ^ 0x55, 0, asked.body);
        if intact {
            process(server, asked.id);
        }
        let hold_ms = if server.origin == AFTER_ORIGIN {
            AFTER_HOLD_MS
        } else {
            H1_ANSWER_MS.max(asked.hold_ms)
        };
        sleep(&server.net, hold_ms).await;
        let (status, length) = if intact {
            (200, asked.length)
        } else {
            (400, 0)
        };
        let closing = matches!(server.origin, MEMORY_ORIGIN | GROUP_ORIGIN);
        let connection = if closing { "connection: close\r\n" } else { "" };
        let mut out =
            format!("HTTP/1.1 {status} OK\r\ncontent-length: {length}\r\n{connection}\r\n")
                .into_bytes();
        out.extend_from_slice(&pattern(asked.id, 0, length));
        if tls.write_all(&out).await.is_err() || tls.flush().await.is_err() || closing {
            let _ = tls.shutdown().await;
            return;
        }
        if server.origin == SHUT_ORIGIN {
            sleep(&server.net, SHUT_IDLE_MS).await;
            let _ = tls.shutdown().await;
            return;
        }
    }
}

struct OneChunk(Option<Vec<u8>>);

impl Stream for OneChunk {
    type Item = Result<Vec<u8>, anon_rpc::Error>;

    fn poll_next(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        Poll::Ready(self.0.take().map(Ok))
    }
}

fn h1_coding(head: &str) -> Option<Vec<u8>> {
    head.split("\r\n").find_map(|line| {
        let (name, value) = line.split_once(':')?;
        name.eq_ignore_ascii_case("accept-encoding")
            .then(|| value.trim().as_bytes().to_vec())
    })
}

fn gzip_body(gzip: GzipAsked, coding: Option<&[u8]>) -> (Vec<u8>, Vec<u8>) {
    let offers = coding.is_some_and(|coding| coding.windows(4).any(|window| window == b"gzip"));
    let (payload, wire) = gzip.peer;
    let body = if offers { wire } else { payload };
    let mut head = b"HTTP/1.1 200 OK\r\n".to_vec();
    if let Some(coding) = coding {
        write!(
            head,
            "x-seen-accept-encoding: {}\r\n",
            String::from_utf8_lossy(coding)
        )
        .unwrap();
    }
    if offers {
        head.extend_from_slice(b"content-encoding: gzip\r\n");
    }
    if gzip.sized {
        write!(head, "content-length: {}\r\n\r\n", body.len()).unwrap();
    } else {
        write!(
            head,
            "transfer-encoding: chunked\r\n\r\n{:x}\r\n",
            body.len()
        )
        .unwrap();
    }
    (body, head)
}

async fn answer_gzip_h1(
    server: &Server,
    tls: &mut Box<ServerTls>,
    gzip: GzipAsked,
    head: &str,
) -> bool {
    let (end, sized) = (gzip.end, gzip.sized);
    let (body, head) = gzip_body(gzip, h1_coding(head).as_deref());
    let mut out = head;
    let whole = end == GzipEnd::Whole;
    let stop = if whole { body.len() } else { body.len() / 2 };
    out.extend_from_slice(&body[..stop]);
    if whole && !sized {
        out.extend_from_slice(if body.is_empty() {
            b"\r\n"
        } else {
            b"\r\n0\r\n\r\n"
        });
    }
    sleep(&server.net, H1_ANSWER_MS).await;
    let written = tls.write_all(&out).await.is_ok() && tls.flush().await.is_ok();
    if !written || !whole {
        let _ = tls.shutdown().await;
        return false;
    }
    true
}

struct SimTor {
    net: Arc<dyn Net>,
    name: Name,
    opens_left: Arc<Mutex<usize>>,
    muted: Arc<Mutex<bool>>,
    kept: Arc<Mutex<Kept>>,
}

impl Network for SimTor {
    fn name(&self) -> Name {
        self.name
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(SimTor {
            net: Arc::clone(&self.net),
            name: self.name,
            opens_left: Arc::clone(&self.opens_left),
            muted: Arc::clone(&self.muted),
            kept: Arc::clone(&self.kept),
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
        let mute = port == PORT_BASE + MUTE_ORIGIN
            && !std::mem::replace(&mut *self.muted.lock().unwrap(), true);
        let kept = Arc::clone(&self.kept);
        let opens = {
            let mut left = self.opens_left.lock().unwrap();
            let opens = *left > 0;
            *left = left.saturating_sub(1);
            opens
        };
        let name = self.name;
        Box::pin(async move {
            sleep(&net, TOR_OPEN_MS).await;
            if !opens {
                std::future::pending::<()>().await;
            }
            let inner = net
                .connect(SocketAddr::new(SERVER, port))
                .await
                .map_err(|error| {
                    NetworkError::new(name, ErrorCode::NetworkError, error.to_string())
                })?;
            let chunk = WRITE_BYTES_MIN + draw(&*net, WRITE_BYTES_SPREAD);
            let mute_at_ms = mute.then(|| net.now_ms() + MUTE_AFTER_MS);
            kept.lock().unwrap().open += 1;
            Ok(Box::new(Throttled {
                kept,
                resting: false,
                inner,
                lossy: port == PORT_BASE + LOSSY_ORIGIN,
                net,
                chunk: usize::try_from(chunk).unwrap(),
                pause: None,
                mute_at_ms,
            }) as Box<dyn ByteStream>)
        })
    }
}

fn ended(error: poll_loop::NetError) -> poll_loop::NetError {
    match error {
        poll_loop::NetError::Reset => poll_loop::NetError::Failed(LOST_KIND),
        other => other,
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Kept {
    open: usize,
    resting: usize,
}

impl Throttled {
    fn set_resting(&mut self, resting: bool) {
        if resting != self.resting {
            self.resting = resting;
            let mut kept = self.kept.lock().unwrap();
            kept.resting = if resting {
                kept.resting + 1
            } else {
                kept.resting - 1
            };
        }
    }
}

impl Drop for Throttled {
    fn drop(&mut self) {
        self.set_resting(false);
        self.kept.lock().unwrap().open -= 1;
    }
}

struct Throttled {
    kept: Arc<Mutex<Kept>>,
    resting: bool,
    inner: Box<dyn ByteStream>,
    lossy: bool,
    net: Arc<dyn Net>,
    chunk: usize,
    pause: Option<BoxFuture<Result<(), poll_loop::NetError>>>,
    mute_at_ms: Option<u64>,
}

impl ByteStream for Throttled {
    fn poll_read(
        &mut self,
        cx: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, poll_loop::NetError>> {
        let read = ready!(self.inner.poll_read(cx, buf)).map_err(ended);
        if self.lossy && read == Ok(0) {
            return Poll::Ready(Err(poll_loop::NetError::Failed(LOST_KIND)));
        }
        Poll::Ready(read)
    }

    fn poll_write(
        &mut self,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<Result<usize, poll_loop::NetError>> {
        self.set_resting(false);
        if self.mute_at_ms.is_some_and(|at| self.net.now_ms() >= at) {
            return Poll::Ready(Err(ended(poll_loop::NetError::Reset)));
        }
        if let Some(pause) = self.pause.as_mut() {
            ready!(pause.as_mut().poll(cx)).ok();
            self.pause = None;
        }
        let take = buf.len().min(self.chunk);
        let written = ready!(self.inner.poll_write(cx, &buf[..take])).map_err(ended);
        if written.is_ok() {
            let due_ms = self.net.now_ms() + WRITE_PAUSE_MS;
            self.pause = Some(self.net.sleep_until_ms(due_ms));
        }
        Poll::Ready(written)
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), poll_loop::NetError>> {
        self.inner.poll_close(cx)
    }

    fn answered(&self) -> Option<bool> {
        self.inner.answered()
    }

    fn rest(&mut self) -> bool {
        self.set_resting(true);
        true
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
    hold_ms: u64,
    cancel_ms: Option<u64>,
    read_ms: u64,
    gzip: Option<GzipCall>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ask {
    Open,
    Gzip,
    Range,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GzipEnd {
    Whole,
    Reset,
    Close,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct GzipCall {
    shape: Option<GzipShape>,
    seed: u64,
    ask: Ask,
    end: GzipEnd,
    sized: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Got {
    Intact,
    Differs,
    Short,
    Cancelled,
    Wrong(&'static str),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Report {
    id: u64,
    answer: Result<Got, ErrorCode>,
    done_ms: u64,
    invites_resend: bool,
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
            hold_ms: 0,
            cancel_ms: (id % CANCEL_EVERY == 5).then(|| draw(net, CANCEL_MS_MAX)),
            read_ms: 0,
            gzip: None,
        });
    }
    let patterns = patterns().into_iter().chain(silent_patterns());
    for (at, (origin, start_ms, hold_ms, cancel_ms, length, body)) in
        (CALLS + LATE_CALLS..).zip(patterns)
    {
        calls.push(Call {
            id: at,
            origin,
            key: None,
            length: length.unwrap_or_else(|| draw(net, BODY_BYTES_MAX)),
            body,
            start_ms,
            hold_ms,
            cancel_ms,
            read_ms: match origin {
                SLOW_ORIGIN if length == Some(SLOW_BYTES) => SLOW_READ_MS,
                CLOSE_ORIGIN => CLOSE_READ_MS,
                PAD_ORIGIN => PAD_READ_MS,
                _ => 0,
            },
            gzip: None,
        });
    }
    if plan.crowd {
        crowd(net, &mut calls);
    }
    let first = u64::try_from(calls.len()).unwrap();
    calls.extend(gzip_calls(net, first));
    calls
}

fn crowd(net: &dyn Net, calls: &mut Vec<Call>) {
    let crowded = (CROWD_BASE..CROWD_BASE + CROWD_ORIGINS).map(|origin| (origin, "k0", 0));
    let pair = [(CROWD_BASE, "k1", CROWD_PAIR_MS); 2];
    for (origin, key, start_ms) in crowded.chain(pair) {
        calls.push(Call {
            id: u64::try_from(calls.len()).unwrap(),
            origin,
            key: Some(key),
            length: draw(net, BODY_BYTES_MAX),
            body: 0,
            start_ms,
            hold_ms: 0,
            cancel_ms: None,
            read_ms: 0,
            gzip: None,
        });
    }
}

fn gzip_call(net: &dyn Net, id: u64, origin: u16, end: GzipEnd) -> Call {
    let ask = match (end, draw(net, 6)) {
        (GzipEnd::Whole, 0) => Ask::Gzip,
        (GzipEnd::Whole, 1) => Ask::Range,
        _ => Ask::Open,
    };
    let shapes = if ask == Ask::Open && end == GzipEnd::Whole {
        GZIP_SHAPES + 1
    } else {
        2
    };
    let shape = GzipShape::ALL
        .get(usize::try_from(draw(net, u64::try_from(shapes).unwrap())).unwrap())
        .copied();
    Call {
        id,
        origin,
        key: None,
        length: 0,
        body: 0,
        start_ms: 0,
        hold_ms: 0,
        cancel_ms: None,
        read_ms: 0,
        gzip: Some(GzipCall {
            shape,
            seed: draw(net, u64::MAX),
            ask,
            end,
            sized: draw(net, 2) == 0,
        }),
    }
}

fn gzip_calls(net: &dyn Net, first: u64) -> Vec<Call> {
    let mut calls = Vec::new();
    for at in 0..GZIP_CALLS {
        let end = if at == 0 {
            GzipEnd::Reset
        } else {
            GzipEnd::Whole
        };
        let mut call = gzip_call(net, first + at, GZIP_ORIGIN, end);
        if let (1, Some(gzip)) = (at, call.gzip.as_mut()) {
            (gzip.ask, gzip.shape) = (Ask::Open, None);
        }
        calls.push(call);
    }
    for at in 0..GZIP_CLOSE_CALLS {
        let end = if at == 0 {
            GzipEnd::Close
        } else {
            GzipEnd::Whole
        };
        calls.push(gzip_call(
            net,
            first + GZIP_CALLS + at,
            GZIP_CLOSE_ORIGIN,
            end,
        ));
    }
    calls
}

fn gzip_path(call: &GzipCall) -> String {
    let shape = call
        .shape
        .and_then(|shape| GzipShape::ALL.iter().position(|each| *each == shape))
        .unwrap_or(GZIP_SHAPES);
    let end = match call.end {
        GzipEnd::Whole => 0,
        GzipEnd::Reset => 1,
        GzipEnd::Close => 2,
    };
    format!("/gz/{shape}/{}/{end}/{}", call.seed, u8::from(call.sized))
}

struct GzipAsked {
    peer: (Vec<u8>, Vec<u8>),
    end: GzipEnd,
    sized: bool,
}

fn gzip_asked(path: &str) -> Option<GzipAsked> {
    let mut parts = path.strip_prefix("/gz/")?.split('/');
    let shape: usize = parts.next()?.parse().ok()?;
    let seed: u64 = parts.next()?.parse().ok()?;
    let end = match parts.next()? {
        "0" => GzipEnd::Whole,
        "1" => GzipEnd::Reset,
        _ => GzipEnd::Close,
    };
    let sized = parts.next()? == "1";
    let peer = if let Some(shape) = GzipShape::ALL.get(shape) {
        let peer = gzip_peer(*shape, seed);
        (peer.payload, peer.wire)
    } else {
        let payload = pattern(seed % 251, 0, u64::try_from(GZIP_STORED_BYTES).unwrap());
        let wire = stored_gzip(&payload);
        (payload, wire)
    };
    Some(GzipAsked { peer, end, sized })
}

type Pattern = (u16, u64, u64, Option<u64>, Option<u64>, u64);

fn patterns() -> [Pattern; 41] {
    [
        (PAIR_ORIGIN, 0, 0, None, Some(BIG_BYTES), 0),
        (LONE_ORIGIN, 0, 0, None, None, 0),
        (PAIR_ORIGIN, 0, 0, None, None, 0),
        (AFTER_ORIGIN, 0, 0, None, None, 0),
        (AFTER_ORIGIN, AFTER_MS, 0, None, None, 0),
        (MEMORY_ORIGIN, 0, 0, None, None, 0),
        (MEMORY_ORIGIN, 0, 0, None, None, 0),
        (MEMORY_ORIGIN, MEMORY_AGAIN_MS, 0, None, None, 0),
        (MEMORY_ORIGIN, MEMORY_AGAIN_MS, 0, None, None, 0),
        (LEAD_ORIGIN, 0, LEAD_HOLD_MS, Some(LEAD_CANCEL_MS), None, 0),
        (
            LEAD_ORIGIN,
            0,
            LEAD_PARTNER_HOLD_MS,
            None,
            Some(LEAD_BODY_BYTES),
            0,
        ),
        (QUEUE_ORIGIN, 0, QUEUE_HOLD_MS, None, None, 0),
        (QUEUE_ORIGIN, 0, 0, None, None, 0),
        (
            QUEUE_ORIGIN,
            QUEUE_CANCEL_START_MS,
            0,
            Some(QUEUE_CANCEL_MS),
            None,
            0,
        ),
        (FAIL_ORIGIN, 0, 0, None, None, 0),
        (FAIL_ORIGIN, 0, 0, None, None, 0),
        (FAIL_ORIGIN, 0, 0, None, None, 0),
        (CUT_ORIGIN, 0, 0, None, None, CUT_SMALL_BYTES),
        (CUT_ORIGIN, 0, 0, None, None, CUT_LARGE_BYTES),
        (SLOW_ORIGIN, 0, 0, None, Some(SLOW_BYTES), 0),
        (SLOW_ORIGIN, 0, 0, None, Some(SLOW_BYTES), 0),
        (SLOW_ORIGIN, 0, 0, None, Some(SLOW_BYTES), 0),
        (SLOW_ORIGIN, 0, 0, None, Some(SLOW_BYTES), 0),
        (SLOW_ORIGIN, SLOW_PARTNER_MS, 0, None, None, 0),
        (CLOSE_ORIGIN, 0, 0, None, Some(CLOSE_BYTES), 0),
        (CLOSE_ORIGIN, 0, 0, None, Some(CLOSE_BYTES), 0),
        (PAD_ORIGIN, 0, 0, Some(PAD_CANCEL_MS), None, 0),
        (PAD_ORIGIN, 0, 0, Some(PAD_CANCEL_MS), None, 0),
        (MUTE_ORIGIN, 0, 0, None, None, 0),
        (MUTE_ORIGIN, 0, 0, None, None, 0),
        (MUTE_ORIGIN, MUTE_LATE_MS, 0, None, None, 0),
        (SHUT_ORIGIN, 0, 0, None, None, 0),
        (SHUT_ORIGIN, SHUT_AGAIN_MS, 0, None, None, SHUT_BODY_BYTES),
        (GROUP_ORIGIN, 0, 0, None, None, 0),
        (GROUP_ORIGIN, 0, 0, None, None, 0),
        (GROUP_ORIGIN, GROUP_AGAIN_MS, 0, None, None, 0),
        (GROUP_ORIGIN, GROUP_LAST_MS, 0, None, None, 0),
        (ALONE_ORIGIN, 0, 0, None, None, 0),
        (ALONE_ORIGIN, 0, 0, None, None, 0),
        (ALONE_ORIGIN, GROUP_AGAIN_MS, 0, None, None, 0),
        (ALONE_ORIGIN, GROUP_LAST_MS, 0, None, None, 0),
    ]
}

fn silent_patterns() -> [Pattern; 13] {
    [
        (PING_ORIGIN, 0, 0, Some(PING_CANCEL_MS), None, 0),
        (PING_ORIGIN, 0, 0, Some(PING_CANCEL_MS), None, 0),
        (PING_ORIGIN, PING_LATE_MS, 0, None, None, 0),
        (QUIET_ORIGIN, 0, 0, Some(QUIET_CANCEL_MS), None, 0),
        (QUIET_ORIGIN, 0, 0, Some(QUIET_CANCEL_MS), None, 0),
        (QUIET_ORIGIN, QUIET_LATE_MS, 0, None, None, 0),
        (QUIET_ORIGIN, QUIET_NEXT_MS, 0, None, None, 0),
        (UPLOAD_ORIGIN, 0, 0, None, None, UPLOAD_BYTES),
        (UPLOAD_ORIGIN, 0, 0, None, None, 0),
        (
            UPLOAD_ORIGIN,
            UPLOAD_CANCEL_START_MS,
            0,
            Some(UPLOAD_CANCEL_MS),
            None,
            0,
        ),
        (FULL_ORIGIN, 0, 0, Some(FULL_CANCEL_MS), None, 0),
        (FULL_ORIGIN, 0, 0, Some(FULL_CANCEL_MS), None, 0),
        (FULL_ORIGIN, FULL_LATE_MS, 0, None, None, 0),
    ]
}

fn gzip_request(call: &Call, gzip: &GzipCall) -> Request {
    let url = format!(
        "https://rpc.sim:{}{}",
        PORT_BASE + call.origin,
        gzip_path(gzip)
    );
    let request = Request::get(url);
    match gzip.ask {
        Ask::Open => request,
        Ask::Gzip => request.header("Accept-Encoding", "gzip").unwrap(),
        Ask::Range => request.header("Range", "bytes=0-").unwrap(),
    }
}

fn request(call: &Call) -> Request {
    if let Some(gzip) = &call.gzip {
        return gzip_request(call, gzip);
    }
    let url = format!(
        "https://rpc.sim:{}/{}/{}/{}/{}/{}",
        PORT_BASE + call.origin,
        call.key.unwrap_or("-"),
        call.id,
        call.length,
        call.body,
        call.hold_ms
    );
    let request = if call.body == 0 {
        Request::get(url)
    } else if call.origin == SHUT_ORIGIN {
        let chunk = Some(pattern(call.id ^ 0x55, 0, call.body));
        Request::post(url).with_body(Body::from_stream(OneChunk(chunk)))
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
    let fetched = fetch_body(&worker, &net, &call);
    let answer = match call.cancel_ms {
        None => fetched.await,
        Some(cancel_ms) => {
            let mut fetched = Box::pin(fetched);
            let mut timer = net.sleep_until_ms(net.now_ms() + cancel_ms);
            poll_fn(|cx| {
                if let Poll::Ready(answer) = fetched.as_mut().poll(cx) {
                    return Poll::Ready(answer);
                }
                timer.as_mut().poll(cx).map(|_| Ok(Got::Cancelled))
            })
            .await
        }
    };
    Report {
        id: call.id,
        answer: answer.map_err(|(code, _)| code),
        done_ms: net.now_ms(),
        invites_resend: matches!(answer, Err((_, true))),
    }
}

fn failure(error: &anon_rpc::Error) -> (ErrorCode, bool) {
    (error.code(), error.is_tor_exit_failure())
}

fn gzip_got(
    gzip: &GzipCall,
    seen: Option<&[u8]>,
    (coded, sized): (bool, bool),
    bytes: &[u8],
) -> Got {
    let wanted_seen: Option<&[u8]> = match gzip.ask {
        Ask::Open | Ask::Gzip => Some(b"gzip"),
        Ask::Range => None,
    };
    if seen != wanted_seen {
        return Got::Wrong("Accept-Encoding went out over the caller's");
    }
    if gzip.ask == Ask::Open && (coded || sized) {
        return Got::Wrong("a decoded gzip response kept its length or coding");
    }
    if gzip.end != GzipEnd::Whole {
        return Got::Wrong("a gzip body cut mid-member reached the caller");
    }
    match (gzip.ask, gzip.shape) {
        (Ask::Open, Some(GzipShape::Truncated)) => {
            return Got::Wrong("a truncated gzip body ended clean");
        }
        (Ask::Open, Some(GzipShape::Corrupt)) => return Got::Wrong("a corrupt gzip body decoded"),
        (Ask::Open, Some(GzipShape::Bomb)) => return Got::Wrong("a gzip bomb decoded"),
        _ => {}
    }
    let Some(asked) = gzip_asked(&gzip_path(gzip)) else {
        return Got::Differs;
    };
    let (payload, wire) = asked.peer;
    let wanted = if gzip.ask == Ask::Gzip { wire } else { payload };
    if bytes == wanted.as_slice() {
        Got::Intact
    } else if bytes.len() < wanted.len() {
        Got::Short
    } else {
        Got::Differs
    }
}

async fn fetch_gzip(
    worker: &AnonRpcWorker,
    call: &Call,
    gzip: &GzipCall,
) -> Result<Got, (ErrorCode, bool)> {
    let response = worker
        .fetch(request(call))
        .await
        .map_err(|error| failure(&error))?;
    let headers = response.headers();
    let seen = headers.get("x-seen-accept-encoding").map(<[u8]>::to_vec);
    let coded = headers.contains("content-encoding");
    let sized = headers.contains("content-length");
    let bytes = response
        .into_body()
        .bytes()
        .await
        .map_err(|error| failure(&error))?;
    Ok(gzip_got(gzip, seen.as_deref(), (coded, sized), &bytes))
}

async fn fetch_body(
    worker: &AnonRpcWorker,
    net: &Arc<dyn Net>,
    call: &Call,
) -> Result<Got, (ErrorCode, bool)> {
    if let Some(gzip) = &call.gzip {
        return fetch_gzip(worker, call, gzip).await;
    }
    let response = worker
        .fetch(request(call))
        .await
        .map_err(|error| failure(&error))?;
    if response.status() != 200 {
        return Ok(Got::Differs);
    }
    sleep(net, call.read_ms).await;
    let bytes = response
        .into_body()
        .bytes()
        .await
        .map_err(|error| failure(&error))?;
    let wanted = usize::try_from(call.length).unwrap();
    Ok(if bytes.len() < wanted {
        Got::Short
    } else if bytes == pattern(call.id, 0, call.length) {
        Got::Intact
    } else {
        Got::Differs
    })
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
        shutdown: class == Class::Away,
        crowd: seed.is_multiple_of(CROWD_EVERY),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Outcome {
    verdict: Result<(), String>,
    digest: u64,
    heavy_deferrals: u32,
}

fn start_servers(world: &World, net: &Arc<dyn Net>, plan: Plan, ledger: &Shared) {
    let crowd = if plan.crowd {
        CROWD_BASE..CROWD_BASE + CROWD_ORIGINS
    } else {
        0..0
    };
    for origin in (0..SERVERS).chain(crowd) {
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

fn sim_roots() -> TlsRoots {
    TlsRoots::from_der_roots(include_bytes!(
        "../../../../libs/tls-stream/interop/tests/certs/ed25519-rpc.sim/root.der"
    ))
    .unwrap()
}

fn run(seed: u64, canary: Option<&str>) -> Outcome {
    let world = World::new(seed);
    world.set_faults(faults(seed));
    world.set_heavy_deferrals(HEAVY_DEFERRALS_PER_MILLE);
    anon_rpc::sim::arm(canary);
    let net = world.net();
    let ledger = Shared::default();
    let plan = plan(seed, &*net);
    start_servers(&world, &net, plan, &ledger);
    let roots = sim_roots();
    let tor = Arc::new(SimTor {
        net: Arc::clone(&net),
        name: Name::Tor,
        opens_left: Arc::new(Mutex::new(usize::MAX)),
        muted: Arc::new(Mutex::new(false)),
        kept: Arc::default(),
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
    if plan.shutdown {
        let (closing, closer_net) = (Arc::clone(&worker), Arc::clone(&net));
        net.spawn(Box::pin(async move {
            sleep(&closer_net, SHUTDOWN_MS).await;
            closing.close();
        }))
        .unwrap();
    }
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
        heavy_deferrals: world.heavy_deferrals(),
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
    if let Some((id, times)) = ledger.processed.iter().find(|(_, times)| **times > 1) {
        return Err(format!(
            "a server processed one request twice: id {id}, {times} times"
        ));
    }
    if clean(seed) && !plan.shutdown && plan.crowd {
        judge_crowd(ledger)?;
    }
    if clean(seed) && !plan.shutdown {
        judge_memory(ledger)?;
        judge_failed_leader(plan, calls, &by_id)?;
    }
    if clean(seed) && plan.class != Class::Away {
        judge_patterns(ledger)?;
    }
    if clean(seed) && !plan.shutdown {
        judge_group(ledger)?;
        judge_alone(ledger)?;
    }
    if ledger.padded > PAD_WINDOW_BYTES {
        return Err(format!(
            "padding grew an unread stream's window: {} bytes of data sent",
            ledger.padded
        ));
    }
    for call in calls {
        let Some(report) = by_id.get(&call.id) else {
            return Err(format!("a call never settled: {call:?}"));
        };
        judge_sharing(seed, plan, call, report, ledger)?;
        let shared = shares_a_connection(ledger, calls, &by_id, (call, report));
        let known_http1 = ledger.records.iter().any(|record| {
            record.origin == call.origin
                && record.offered_h2
                && !record.h2
                && record.at_ms < call.start_ms
                && record.keys.contains(call.key.unwrap_or("-"))
        });
        judge_call(seed, plan, call, report, (shared, known_http1))?;
    }
    for record in &ledger.records {
        if record.keys.len() > 1 {
            return Err(format!("a connection carried two keys: {record:?}"));
        }
        if record.offered_h2 && alone(calls, record) {
            return Err(format!("a lone call offered h2: {record:?}"));
        }
    }
    if clean(seed) {
        judge_connections(plan, calls, ledger)?;
    }
    Ok(())
}

fn shares_a_connection(
    ledger: &Ledger,
    calls: &[Call],
    by_id: &BTreeMap<u64, &Report>,
    (call, report): (&Call, &Report),
) -> bool {
    let Some(record) = ledger
        .records
        .iter()
        .find(|record| record.h2 && record.ids.contains(&call.id))
    else {
        return false;
    };
    calls.iter().any(|other| {
        let done_ms = by_id.get(&other.id).map_or(0, |theirs| theirs.done_ms);
        let overlaps = other.start_ms < report.done_ms && done_ms > call.start_ms;
        let unseen = !ledger
            .records
            .iter()
            .any(|seen| seen.ids.contains(&other.id));
        other.id != call.id
            && other.origin == call.origin
            && other.key == call.key
            && overlaps
            && (record.ids.contains(&other.id)
                || unseen
                    && done_ms > record.at_ms
                    && other.start_ms + JOIN_WINDOW_MS >= record.at_ms)
    })
}

fn alone(calls: &[Call], record: &Record) -> bool {
    let Some(key) = record.keys.first() else {
        return false;
    };
    let group = calls
        .iter()
        .filter(|call| call.origin == record.origin && call.key.unwrap_or("-") == key.as_str());
    group.count() == 1
}

fn judge_patterns(ledger: &Ledger) -> Result<(), String> {
    let at = |origin: u16| -> Vec<&Record> {
        ledger
            .records
            .iter()
            .filter(|record| record.origin == origin)
            .collect()
    };
    let pair = at(PAIR_ORIGIN);
    if !matches!(pair.as_slice(), [record] if record.offered_h2) {
        return Err(format!(
            "two calls that arrived together did not share one h2 connection: {pair:?}"
        ));
    }
    let after = at(AFTER_ORIGIN);
    if !matches!(after.as_slice(), [lone, joined] if !lone.offered_h2 && joined.offered_h2) {
        return Err(format!(
            "a call after a lone call's hello did not open one connection that offers h2: {after:?}"
        ));
    }
    Ok(())
}

fn judge_crowd(ledger: &Ledger) -> Result<(), String> {
    let pair: Vec<&Record> = ledger
        .records
        .iter()
        .filter(|record| record.origin == CROWD_BASE && record.keys.contains("k1"))
        .collect();
    if !matches!(pair.as_slice(), [record] if record.h2) {
        return Err(format!(
            "two calls on one key took no shared connection while another key's handshakes were under way: {pair:?}"
        ));
    }
    Ok(())
}

fn judge_memory(ledger: &Ledger) -> Result<(), String> {
    let offers: Vec<&Record> = ledger
        .records
        .iter()
        .filter(|record| record.origin == MEMORY_ORIGIN && record.offered_h2)
        .collect();
    if offers.len() > 1 {
        return Err(format!(
            "an origin that chose HTTP/1.1 was offered h2 again: {offers:?}"
        ));
    }
    Ok(())
}

fn judge_group(ledger: &Ledger) -> Result<(), String> {
    let records: Vec<&Record> = ledger
        .records
        .iter()
        .filter(|record| record.origin == GROUP_ORIGIN)
        .collect();
    let [grouped, again, last] = records.as_slice() else {
        return Err(format!(
            "an origin that chose h2 and then refused it did not take three connections: {records:?}"
        ));
    };
    if !grouped.h2 || !again.offered_h2 {
        return Err(format!(
            "a lone call to an origin that chose h2 before offered HTTP/1.1 alone: {records:?}"
        ));
    }
    if again.h2 || last.offered_h2 {
        return Err(format!(
            "an origin that chose HTTP/1.1 was offered h2 again: {records:?}"
        ));
    }
    Ok(())
}

fn judge_alone(ledger: &Ledger) -> Result<(), String> {
    let records: Vec<&Record> = ledger
        .records
        .iter()
        .filter(|record| record.origin == ALONE_ORIGIN)
        .collect();
    let [grouped, again, last] = records.as_slice() else {
        return Err(format!(
            "an origin whose lone call used h2 alone did not take three connections: {records:?}"
        ));
    };
    if !grouped.h2 || !again.h2 {
        return Err(format!(
            "a lone call to an origin that chose h2 before offered HTTP/1.1 alone: {records:?}"
        ));
    }
    if last.offered_h2 {
        return Err(format!(
            "a lone call to an origin whose last connection carried one lone call offered h2: {records:?}"
        ));
    }
    Ok(())
}

fn judge_failed_leader(
    plan: Plan,
    calls: &[Call],
    by_id: &BTreeMap<u64, &Report>,
) -> Result<(), String> {
    let failed: Vec<&Report> = calls
        .iter()
        .filter(|call| call.origin == FAIL_ORIGIN)
        .filter(|call| !plan.resets(call.id) && plan.refuses(call.id) < 2)
        .filter_map(|call| by_id.get(&call.id).copied())
        .filter(|report| report.answer != Ok(Got::Intact))
        .collect();
    if failed.len() > 1 {
        return Err(format!("a waiting call failed with its leader: {failed:?}"));
    }
    Ok(())
}

fn judge_sharing(
    seed: u64,
    plan: Plan,
    call: &Call,
    report: &Report,
    ledger: &Ledger,
) -> Result<(), String> {
    if ledger.tries.get(&call.id).is_some_and(|tries| *tries > 2) {
        return Err(format!("a call reached a server three times: {call:?}"));
    }
    let arrived_late = call.cancel_ms.is_some_and(|cancel_ms| {
        ledger
            .arrived_ms
            .get(&call.id)
            .is_some_and(|at| *at > call.start_ms + cancel_ms + DROPPED_ARRIVAL_MS_MAX)
    });
    if clean(seed) && call.origin == UPLOAD_ORIGIN && arrived_late {
        return Err(format!(
            "a dropped call's request left long after it was dropped: {call:?}"
        ));
    }
    let settled_by = SHUTDOWN_MS.max(call.start_ms + call.read_ms) + SHUTDOWN_SETTLE_MS;
    if plan.shutdown && report.done_ms > settled_by {
        return Err(format!(
            "a call outlived the worker's shutdown: {call:?} {report:?}"
        ));
    }
    judge_quiet(seed, plan, call, report)?;
    if report.invites_resend && ledger.arrived_ms.contains_key(&call.id) {
        return Err(format!(
            "a call that reached a server invited a resend: {call:?} {report:?}"
        ));
    }
    if report.answer == Ok(Got::Short) {
        return Err(format!(
            "a short body read as complete: {call:?} {report:?}"
        ));
    }
    let reached = ledger
        .records
        .iter()
        .any(|record| record.ids.contains(&call.id));
    if clean(seed) && call.origin == QUEUE_ORIGIN && call.cancel_ms.is_some() && reached {
        return Err(format!("a cancelled call reached the server: {call:?}"));
    }
    let before_shutdown = !plan.shutdown || report.done_ms < SHUTDOWN_MS;
    let slow_partner = call.origin == SLOW_ORIGIN && call.read_ms == 0;
    let streams_free = usize::try_from(plan.streams).unwrap() > SLOW_READERS;
    if slow_partner && clean(seed) && streams_free && report.done_ms >= SLOW_READ_MS {
        return Err(format!(
            "an unread body stopped another call: {call:?} {report:?}"
        ));
    }
    let partner = call.origin == LEAD_ORIGIN && call.cancel_ms.is_none();
    if partner && clean(seed) && before_shutdown && report.answer != Ok(Got::Intact) {
        return Err(format!(
            "a call failed when its leader was dropped: {call:?} {report:?}"
        ));
    }
    Ok(())
}

fn judge_quiet(seed: u64, plan: Plan, call: &Call, report: &Report) -> Result<(), String> {
    if call.origin == MUTE_ORIGIN && report.done_ms > call.start_ms + MUTE_BOUND_MS {
        return Err(format!(
            "a call outlived a connection that could not write: {call:?} {report:?}"
        ));
    }
    if clean(seed)
        && !plan.shutdown
        && call.origin == MUTE_ORIGIN
        && call.start_ms >= MUTE_LATE_MS
        && report.answer.is_err()
        && !plan.resets(call.id)
    {
        return Err(format!(
            "a call took a connection that could not write: {call:?} {report:?}"
        ));
    }
    if clean(seed)
        && !plan.shutdown
        && call.origin == PING_ORIGIN
        && call.cancel_ms.is_none()
        && (report.answer.is_err() || report.done_ms > call.start_ms + PING_JOIN_BOUND_MS)
        && !plan.resets(call.id)
    {
        return Err(format!(
            "a call joined a connection whose ping went unanswered: {call:?} {report:?}"
        ));
    }
    if clean(seed)
        && !plan.shutdown
        && call.origin == QUIET_ORIGIN
        && call.cancel_ms.is_none()
        && (report.answer.is_err() || report.done_ms > call.start_ms + PING_JOIN_BOUND_MS)
        && !plan.resets(call.id)
    {
        return Err(format!(
            "a call joined a connection quiet for 15 s: {call:?} {report:?}"
        ));
    }
    if clean(seed)
        && !plan.shutdown
        && call.origin == FULL_ORIGIN
        && call.cancel_ms.is_none()
        && (report.answer.is_err() || report.done_ms > FULL_BOUND_MS)
        && !plan.resets(call.id)
    {
        return Err(format!(
            "a call waited for a stream on a connection quiet for 15 s: {call:?} {report:?}"
        ));
    }
    Ok(())
}

fn judge_call(
    seed: u64,
    plan: Plan,
    call: &Call,
    report: &Report,
    (shared, known_http1): (bool, bool),
) -> Result<(), String> {
    if let Some(gzip) = &call.gzip {
        return judge_gzip(seed, plan, call, gzip, report);
    }
    if report.answer == Ok(Got::Differs) {
        return Err(format!("a body differed: {call:?}"));
    }
    let refused_twice = plan.refuses(call.id) == 2;
    let after_shutdown = plan.shutdown && report.done_ms >= SHUTDOWN_MS;
    if report.answer == Ok(Got::Cancelled)
        || after_shutdown
        || refused_twice
        || call.origin == FAIL_ORIGIN
        || call.origin == CUT_ORIGIN
        || call.origin == MUTE_ORIGIN
        || call.origin == PAD_ORIGIN
    {
        return Ok(());
    }
    let waited = report.done_ms.saturating_sub(call.start_ms) >= 2 * H1_HANDSHAKE_MS;
    match plan.role(call.origin) {
        Role::Http1Only if clean(seed) && known_http1 && waited => Err(format!(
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

fn judge_gzip(
    seed: u64,
    plan: Plan,
    call: &Call,
    gzip: &GzipCall,
    report: &Report,
) -> Result<(), String> {
    let code = match report.answer {
        Ok(Got::Intact) => return Ok(()),
        Ok(Got::Wrong(why)) => return Err(format!("{why}: {call:?}")),
        Ok(got) => return Err(format!("a gzip body came back changed: {got:?} {call:?}")),
        Err(code) => code,
    };
    let expected = match (gzip.ask, gzip.shape, gzip.end) {
        (_, _, GzipEnd::Reset | GzipEnd::Close) => true,
        (Ask::Open, Some(GzipShape::Truncated | GzipShape::Corrupt), _) => {
            code == ErrorCode::ProtocolError
        }
        (Ask::Open, Some(GzipShape::Bomb), _) => code == ErrorCode::TooLarge,
        _ => false,
    };
    let excused = !clean(seed)
        || call.origin == GZIP_CLOSE_ORIGIN
        || (plan.shutdown && report.done_ms >= SHUTDOWN_MS);
    if expected || excused {
        return Ok(());
    }
    Err(format!("a gzip call failed with {code:?}: {call:?}"))
}

fn judge_connections(plan: Plan, calls: &[Call], ledger: &Ledger) -> Result<(), String> {
    let cancelled: BTreeSet<(u16, &str)> = calls
        .iter()
        .filter(|call| call.cancel_ms.is_some())
        .map(|call| (call.origin, call.key.unwrap_or("-")))
        .collect();
    let mut counts: BTreeMap<(u16, &str), u32> = BTreeMap::new();
    for record in &ledger.records {
        let Some(key) = record.keys.first() else {
            continue;
        };
        if !record.offered_h2 || matches!(record.origin, GROUP_ORIGIN | ALONE_ORIGIN | MUTE_ORIGIN)
        {
            continue;
        }
        *counts.entry((record.origin, key.as_str())).or_default() += 1;
        if plan.role(record.origin) == Role::Normal && !record.h2 {
            return Err(format!(
                "an h2 server that was offered h2 answered over HTTP/1.1: {record:?}"
            ));
        }
    }
    for ((origin, key), connections) in counts {
        let left = cancelled.contains(&(origin, key));
        if plan.role(origin) == Role::Normal
            && plan.class != Class::Away
            && !left
            && connections > 1
        {
            return Err(format!(
                "an origin and key took two connections that offer h2: origin {origin}, key {key}, {connections}"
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
fn tls_handshakes_take_a_turn_share() {
    let deferrals = |canary| -> u32 {
        run_set(canary)
            .iter()
            .map(|(_, outcome)| outcome.heavy_deferrals)
            .sum()
    };
    assert!(deferrals(None) > 0, "no handshake step waited for a turn");
    assert_eq!(
        deferrals(Some("tls-handshake-skips-its-turn-share")),
        0,
        "the canary still took turn shares"
    );
}

#[test]
fn the_canaries_are_known() {
    for (canary, _) in CANARIES {
        assert!(anon_rpc::sim::is_known(canary), "{canary}");
    }
}

struct Tracked {
    outer: Mutex<Option<std::task::Waker>>,
}

impl std::task::Wake for Tracked {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        if let Some(waker) = self.outer.lock().unwrap().as_ref() {
            waker.wake_by_ref();
        }
    }
}

fn after_one_call(seed: u64, origin: u16, canary: Option<&str>) -> (usize, Kept) {
    let world = World::new(seed);
    anon_rpc::sim::arm(canary);
    let net = world.net();
    let ledger = Shared::default();
    let plan = Plan {
        class: Class::Plain,
        ..plan(seed, &*net)
    };
    start_servers(&world, &net, plan, &ledger);
    let roots = sim_roots();
    let kept = Arc::new(Mutex::new(Kept::default()));
    let tor = Arc::new(SimTor {
        net: Arc::clone(&net),
        name: Name::Tor,
        opens_left: Arc::new(Mutex::new(usize::MAX)),
        muted: Arc::new(Mutex::new(false)),
        kept: Arc::clone(&kept),
    });
    let worker = Arc::new(AnonRpcWorker::for_tests(
        tor,
        Some(Arc::clone(&net)),
        Some(&roots),
    ));
    let call = Call {
        id: 0,
        origin,
        key: None,
        length: BODY_BYTES_MAX,
        body: 0,
        start_ms: 0,
        hold_ms: 0,
        cancel_ms: None,
        read_ms: 0,
        gzip: None,
    };
    let (task_worker, task_net) = (Arc::clone(&worker), Arc::clone(&net));
    let held = world.block_on(async move {
        let tracked = Arc::new(Tracked {
            outer: Mutex::new(None),
        });
        let watch = Arc::downgrade(&tracked);
        let waker = std::task::Waker::from(tracked);
        let mut fetched = Box::pin(fetch_body(&task_worker, &task_net, &call));
        let got = poll_fn(|cx| {
            if let Some(tracked) = watch.upgrade() {
                *tracked.outer.lock().unwrap() = Some(cx.waker().clone());
            }
            fetched.as_mut().poll(&mut Context::from_waker(&waker))
        })
        .await;
        assert_eq!(got, Ok(Got::Intact), "the call reads its body");
        drop(fetched);
        drop(waker);
        sleep(&task_net, SHUTDOWN_SETTLE_MS).await;
        (watch.strong_count(), *kept.lock().unwrap())
    });
    drop(worker);
    held.unwrap()
}

fn lossy_reports(seed: u64, canary: Option<&str>) -> Vec<(bool, Report)> {
    let world = World::new(seed);
    anon_rpc::sim::arm(canary);
    let net = world.net();
    let ledger = Shared::default();
    let plan = Plan {
        class: Class::Plain,
        crowd: false,
        ..plan(seed, &*net)
    };
    let server = Arc::new(Server {
        net: Arc::clone(&net),
        plan,
        ledger: Arc::clone(&ledger),
        origin: LOSSY_ORIGIN,
    });
    let listener = world
        .listen(SocketAddr::new(SERVER, PORT_BASE + LOSSY_ORIGIN))
        .unwrap();
    let config = server_config(&[b"h2", b"http/1.1"], &ledger);
    net.spawn(Box::pin(serve(server, listener, config)))
        .unwrap();
    let roots = TlsRoots::from_der_roots(include_bytes!(
        "../../../../libs/tls-stream/interop/tests/certs/ed25519-rpc.sim/root.der"
    ))
    .unwrap();
    let tor = Arc::new(SimTor {
        net: Arc::clone(&net),
        name: Name::Tor,
        opens_left: Arc::new(Mutex::new(usize::MAX)),
        muted: Arc::new(Mutex::new(false)),
        kept: Arc::default(),
    });
    let worker = AnonRpcWorker::for_tests(tor, Some(Arc::clone(&net)), Some(&roots));
    let worker = Arc::new(worker);
    let calls = (0..LOSSY_CALLS).map(|id| Call {
        id,
        origin: LOSSY_ORIGIN,
        key: None,
        length: 0,
        body: UPLOAD_BYTES,
        start_ms: 0,
        hold_ms: 0,
        cancel_ms: None,
        read_ms: 0,
        gzip: None,
    });
    let placed: Vec<_> = calls
        .map(|call| place(Arc::clone(&worker), Arc::clone(&net), call))
        .collect();
    let reports = world
        .block_on(async move {
            let mut reports = Vec::new();
            let mut placed: Vec<_> = placed.into_iter().map(Box::pin).collect();
            poll_fn(|cx| {
                placed.retain_mut(|call| match call.as_mut().poll(cx) {
                    Poll::Ready(report) => {
                        reports.push(report);
                        false
                    }
                    Poll::Pending => true,
                });
                if placed.is_empty() {
                    Poll::Ready(())
                } else {
                    Poll::Pending
                }
            })
            .await;
            reports
        })
        .unwrap();
    let ledger = ledger.lock().unwrap();
    reports
        .into_iter()
        .map(|report| (ledger.arrived_ms.contains_key(&report.id), report))
        .collect()
}

#[test]
fn a_call_that_never_left_a_lost_connection_is_an_exit_failure() {
    for seed in 0..12 {
        let reports = lossy_reports(seed, None);
        for (arrived, report) in &reports {
            assert_eq!(report.answer, Err(ErrorCode::NetworkError), "seed {seed}");
            assert!(
                !(*arrived && report.invites_resend),
                "seed {seed}: a call that reached a server invited a resend: {report:?}"
            );
        }
        assert!(
            reports
                .iter()
                .any(|(arrived, report)| !arrived && report.invites_resend),
            "seed {seed}: no call that never left was an exit failure: {reports:?}"
        );
    }
    let canary = Some("mux-unsent-loss-unnamed");
    assert!(
        (0..12).all(|seed| lossy_reports(seed, canary)
            .iter()
            .all(|(_, report)| !report.invites_resend)),
        "the canary still named the loss"
    );
}

#[test]
fn a_kept_connection_holds_no_caller() {
    for seed in [0, 1, 2] {
        assert_eq!(
            after_one_call(seed, 0, None).0,
            0,
            "seed {seed}: a kept connection holds its last caller's waker"
        );
    }
    assert!(
        after_one_call(0, 0, Some("shelf-keeps-the-last-caller")).0 > 0,
        "the count misses a waker a kept connection holds"
    );
}

#[test]
fn a_kept_connection_rests() {
    let resting = Kept {
        open: 1,
        resting: 1,
    };
    for origin in [0, SHUT_ORIGIN] {
        for seed in [0, 1, 2] {
            let (_, kept) = after_one_call(seed, origin, None);
            assert_eq!(
                kept, resting,
                "seed {seed}, origin {origin}: the network cannot tell that a kept connection is idle"
            );
        }
        let (_, kept) = after_one_call(0, origin, Some("shelf-hides-idle-connections"));
        assert_ne!(
            kept, resting,
            "origin {origin}: the check misses a connection that hides"
        );
    }
}

#[test]
fn a_connection_that_served_calls_together_rests() {
    let resting = Kept {
        open: 1,
        resting: 1,
    };
    for seed in [0, 1, 2] {
        let Ran { intact, kept, .. } = calls_over(Name::Nym, seed, usize::MAX, &[4], None);
        assert_eq!(intact, 4, "seed {seed}: a call lost its body");
        assert_eq!(
            kept,
            [resting],
            "seed {seed}: an idle connection looks busy"
        );
    }
    let canary = Some("shared-connection-never-rests");
    let Ran { kept, .. } = calls_over(Name::Nym, 0, usize::MAX, &[4], canary);
    assert_ne!(
        kept,
        [resting],
        "the check misses a connection that looks busy"
    );
}

struct Ran {
    intact: usize,
    kept: Vec<Kept>,
    offers: Vec<bool>,
}

async fn intact_of(
    worker: &Arc<AnonRpcWorker>,
    net: &Arc<dyn Net>,
    together: usize,
    origins: usize,
) -> usize {
    let mut intact = 0;
    let calls: Vec<Call> = (0..together)
        .map(|id| Call {
            id: u64::try_from(id).unwrap(),
            origin: u16::try_from(id % origins).unwrap(),
            key: None,
            length: BODY_BYTES_MAX,
            body: 0,
            start_ms: 0,
            hold_ms: 0,
            cancel_ms: None,
            read_ms: 0,
            gzip: None,
        })
        .collect();
    let mut fetches: Vec<_> = calls
        .iter()
        .map(|call| Some(Box::pin(fetch_body(worker, net, call))))
        .collect();
    poll_fn(|cx| {
        for slot in &mut fetches {
            if let Some(fetch) = slot
                && let Poll::Ready(got) = fetch.as_mut().poll(cx)
            {
                intact += usize::from(got == Ok(Got::Intact));
                *slot = None;
            }
        }
        if fetches.iter().all(Option::is_none) {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    })
    .await;
    intact
}

fn calls_over(name: Name, seed: u64, opens: usize, turns: &[usize], canary: Option<&str>) -> Ran {
    calls_to(1, name, seed, opens, turns, canary)
}

fn calls_to(
    origins: usize,
    name: Name,
    seed: u64,
    opens: usize,
    turns: &[usize],
    canary: Option<&str>,
) -> Ran {
    let world = World::new(seed);
    anon_rpc::sim::arm(canary);
    let net = world.net();
    let ledger = Shared::default();
    let plan = Plan {
        class: Class::Plain,
        ..plan(seed, &*net)
    };
    start_servers(&world, &net, plan, &ledger);
    let roots = sim_roots();
    let kept = Arc::new(Mutex::new(Kept::default()));
    let network = Arc::new(SimTor {
        net: Arc::clone(&net),
        name,
        opens_left: Arc::new(Mutex::new(opens)),
        muted: Arc::new(Mutex::new(false)),
        kept: Arc::clone(&kept),
    });
    let worker = Arc::new(AnonRpcWorker::for_tests(
        network,
        Some(Arc::clone(&net)),
        Some(&roots),
    ));
    let turns = turns.to_vec();
    let (task_worker, task_net) = (Arc::clone(&worker), Arc::clone(&net));
    let ran = world.block_on(async move {
        let mut intact = 0;
        let mut after = Vec::new();
        for together in turns {
            intact += intact_of(&task_worker, &task_net, together, origins).await;
            sleep(&task_net, SHUTDOWN_SETTLE_MS).await;
            after.push(*kept.lock().unwrap());
        }
        (intact, after)
    });
    drop(worker);
    let (intact, kept) = ran.unwrap_or_default();
    let records = &ledger.lock().unwrap().records;
    Ran {
        intact,
        kept,
        offers: records.iter().map(|record| record.offered_h2).collect(),
    }
}

#[test]
fn only_nox_leaves_out_http2() {
    for seed in [0, 1, 2] {
        let offers = |name| calls_over(name, seed, usize::MAX, &[4], None).offers;
        let (nox, nym) = (offers(Name::Nox), offers(Name::Nym));
        assert!(
            !nox.is_empty() && !nox.contains(&true),
            "seed {seed}: Nox offered HTTP/2"
        );
        assert!(nym.contains(&true), "seed {seed}: Nym offered no HTTP/2");
    }
    let canary = Some("nox-offers-http2");
    let offers = calls_over(Name::Nox, 0, usize::MAX, &[4], canary).offers;
    assert!(
        offers.contains(&true),
        "the check misses a call that offers HTTP/2"
    );
}

#[test]
fn a_first_call_over_nox_leaves_spares() {
    let ready = Kept {
        open: 1 + NOX_SPARES,
        resting: 1 + NOX_SPARES,
    };
    for seed in [0, 1, 2] {
        let Ran {
            intact,
            kept: after,
            ..
        } = calls_over(Name::Nox, seed, usize::MAX, &[1, 1 + NOX_SPARES], None);
        assert_eq!(intact, 2 + NOX_SPARES, "seed {seed}: a call failed");
        assert_eq!(
            after,
            [ready, ready],
            "seed {seed}: the first call left no spares, or the next calls passed them by"
        );
    }
    let Ran { kept: after, .. } = calls_over(
        Name::Nox,
        0,
        usize::MAX,
        &[1, 1 + NOX_SPARES],
        Some("first-call-leaves-no-spare"),
    );
    assert_ne!(
        after[0], ready,
        "the check misses a first call without spares"
    );
}

#[test]
fn a_busy_nox_client_opens_no_spares() {
    let calls = 1 + NOX_SPARES;
    let kept = |seed, canary| calls_to(2, Name::Nox, seed, usize::MAX, &[calls], canary).kept;
    let one_each = Kept {
        open: calls,
        resting: calls,
    };
    for seed in [0, 1, 2] {
        assert_eq!(
            kept(seed, None),
            [one_each],
            "seed {seed}: {calls} calls to two hosts opened spares"
        );
    }
    assert_ne!(
        kept(0, Some("spares-ignore-other-hosts")),
        [one_each],
        "the check misses spares for each host"
    );
}

#[test]
fn a_waiting_call_takes_the_connection_that_frees_up() {
    for seed in [0, 1, 2] {
        let Ran { intact, .. } = calls_over(Name::Nox, seed, 1, &[2], None);
        assert_eq!(
            intact, 2,
            "seed {seed}: a call waited for its own connection while another came free"
        );
    }
    let Ran { intact, .. } = calls_over(Name::Nox, 0, 1, &[2], Some("shelf-forgets-waiting-calls"));
    assert!(intact < 2, "the check misses a shelf that forgets a call");
}
