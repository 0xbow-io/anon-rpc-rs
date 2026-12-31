#![expect(
    clippy::disallowed_types,
    reason = "the counting allocator's live total and the hello spy's flag are values the test shares across threads"
)]

#[path = "peer/h2_side.rs"]
mod h2_side;

use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use anon_rpc_tor_wasm::sim::Verdict;
use anon_rpc_tor_wasm::sim::burst::{
    Burst, BurstPlan, Negotiated, Peer, Reply, SENT_CODED, Server, judge_burst, reply_to,
};
use anon_rpc_tor_wasm::sim::canary::{PEER_CANARIES, arm};
use anon_rpc_tor_wasm::sim::cut::judge_cut;
use h2_side::{H2Side, Records};
use rustls::crypto::CryptoProvider;
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::server::{ClientHello, ResolvesServerCert};
use rustls::sign::{CertifiedKey, SingleCertAndKey};
use rustls::{ProtocolVersion, ServerConfig, ServerConnection, SupportedProtocolVersion};

const SEEDS: &[u64] = &[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 24, 25, 49, 95, 2161,
];
const HOST: &str = "rpc.sim";
const NOW_S: u64 = 1_766_000_000;
const ROOT: &[u8] =
    include_bytes!("../../../../libs/tls-stream/interop/tests/certs/ed25519-rpc.sim/root.der");
const LEAF: &[u8] =
    include_bytes!("../../../../libs/tls-stream/interop/tests/certs/ed25519-rpc.sim/leaf.der");
const LEAF_KEY: &[u8] =
    include_bytes!("../../../../libs/tls-stream/interop/tests/certs/ed25519-rpc.sim/leaf-key.der");
const ED25519_PKCS8_PREFIX: [u8; 16] = [
    0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
];
const IMPOSTOR_SEED: [u8; 32] = [7; 32];
const REQUEST_BYTES_MAX: usize = 1 << 16;
const READ_CHUNK_BYTES: usize = 4_096;
const IO_ROUNDS_MAX: usize = 1_024;

struct Counting;

static LIVE_BYTES: AtomicU64 = AtomicU64::new(0);

#[expect(
    unsafe_code,
    reason = "a global allocator that counts live bytes, to measure idle connections"
)]
// SAFETY: every method forwards to `System` with the caller's layout and pointer unchanged, and only counts sizes.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        LIVE_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: the caller's layout goes to `System` unchanged.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE_BYTES.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: the pointer came from `alloc` or `realloc` with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        LIVE_BYTES.fetch_add(new_size as u64, Ordering::Relaxed);
        LIVE_BYTES.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: the pointer came from this allocator with this layout.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

const ALPN_H2: &[u8] = b"h2";
const ALPN_HTTP1: &[u8] = b"http/1.1";
const PINGS_IN_A_FLOOD: usize = 200;
const GOAWAY: u8 = 0x7;

#[derive(Debug)]
struct Spy {
    inner: Arc<dyn ResolvesServerCert>,
    offered_h2: Arc<AtomicBool>,
}

impl ResolvesServerCert for Spy {
    fn resolve(&self, hello: ClientHello<'_>) -> Option<Arc<CertifiedKey>> {
        let offered = hello
            .alpn()
            .is_some_and(|mut protocols| protocols.any(|protocol| protocol == ALPN_H2));
        self.offered_h2.store(offered, Ordering::Relaxed);
        self.inner.resolve(hello)
    }
}

enum Mode {
    Handshaking,
    Http1 { request: Vec<u8> },
    Http2(Box<H2Side>),
    Silent,
}

struct Served {
    tls: ServerConnection,
    server: Server,
    mode: Mode,
    offered_h2: Arc<AtomicBool>,
    goaway: bool,
    close_notify: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Speaks {
    Tls13,
    Tls13P256,
    Tls12P256,
}

impl Speaks {
    fn draw(seed: u64) -> Self {
        match seed % 3 {
            0 => Self::Tls13,
            1 => Self::Tls12P256,
            _ => Self::Tls13P256,
        }
    }

    fn provider(self) -> CryptoProvider {
        let mut provider = rustls::crypto::ring::default_provider();
        if self != Self::Tls13 {
            provider.kx_groups = vec![rustls::crypto::ring::kx_group::SECP256R1];
        }
        provider
    }

    fn version(self) -> &'static SupportedProtocolVersion {
        match self {
            Self::Tls13 | Self::Tls13P256 => &rustls::version::TLS13,
            Self::Tls12P256 => &rustls::version::TLS12,
        }
    }
}

struct Rustls {
    speaks: Speaks,
    resolvers: [Arc<dyn ResolvesServerCert>; 2],
    conns: BTreeMap<u32, Served>,
    records: BTreeMap<u32, Records>,
    negotiated: BTreeMap<u32, Negotiated>,
}

fn resolver(key: Vec<u8>) -> Arc<dyn ResolvesServerCert> {
    let provider = rustls::crypto::ring::default_provider();
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key));
    let signing = provider
        .key_provider
        .load_private_key(key)
        .expect("a signing key");
    let certs = vec![CertificateDer::from(LEAF.to_vec())];
    Arc::new(SingleCertAndKey::from(CertifiedKey::new(certs, signing)))
}

fn config(
    speaks: Speaks,
    inner: &Arc<dyn ResolvesServerCert>,
    server: Server,
    spy: &Arc<AtomicBool>,
) -> Arc<ServerConfig> {
    let provider = Arc::new(speaks.provider());
    let resolver = Spy {
        inner: Arc::clone(inner),
        offered_h2: Arc::clone(spy),
    };
    let mut config = ServerConfig::builder_with_provider(provider)
        .with_protocol_versions(&[speaks.version()])
        .expect("the versions")
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(resolver));
    config.alpn_protocols = if server == Server::Http1 {
        vec![ALPN_HTTP1.to_vec()]
    } else {
        vec![ALPN_H2.to_vec(), ALPN_HTTP1.to_vec()]
    };
    config.send_tls13_tickets = 0;
    Arc::new(config)
}

impl Rustls {
    fn new(seed: u64) -> Self {
        let mut impostor = ED25519_PKCS8_PREFIX.to_vec();
        impostor.extend_from_slice(&IMPOSTOR_SEED);
        Self {
            speaks: Speaks::draw(seed),
            resolvers: [resolver(LEAF_KEY.to_vec()), resolver(impostor)],
            conns: BTreeMap::new(),
            records: BTreeMap::new(),
            negotiated: BTreeMap::new(),
        }
    }
}

struct Answer {
    body: Vec<u8>,
    response: Vec<u8>,
}

fn answer(request: &mut Vec<u8>, server: Server) -> Result<Option<Answer>, String> {
    let Some(end) = request.windows(4).position(|window| window == b"\r\n\r\n") else {
        return Ok(None);
    };
    let head = String::from_utf8_lossy(&request[..end]).to_ascii_lowercase();
    let length: usize = head
        .lines()
        .find_map(|line| line.strip_prefix("content-length: "))
        .map_or(Ok(0), str::parse)
        .map_err(|error| format!("a bad content-length: {error}"))?;
    let whole = end + 4 + length;
    if request.len() < whole {
        return Ok(None);
    }
    let body = request[end + 4..whole].to_vec();
    request.drain(..whole);
    let asked = head.lines().any(|line| line == "accept-encoding: gzip");
    let Reply { coded, data, .. } = reply_to(&body, asked);
    let coding = if coded {
        format!("content-encoding: gzip\r\n{SENT_CODED}: gzip\r\n")
    } else {
        String::new()
    };
    let length = if matches!(server, Server::UntilClose | Server::UntilCut) {
        String::new()
    } else {
        format!("content-length: {}\r\n", data.len())
    };
    let mut response = format!("HTTP/1.1 200 OK\r\n{length}{coding}\r\n").into_bytes();
    response.extend_from_slice(&data);
    Ok(Some(Answer { body, response }))
}

fn flood() -> Vec<u8> {
    let mut frames = vec![0, 0, 0, 4, 0, 0, 0, 0, 0];
    for ping in 0..PINGS_IN_A_FLOOD {
        frames.extend_from_slice(&[0, 0, 8, 6, 0, 0, 0, 0, 0]);
        frames.extend_from_slice(&(ping as u64).to_be_bytes());
    }
    frames
}

fn take_in(served: &mut Served, mut bytes: &[u8]) -> Result<Vec<u8>, String> {
    let mut plain = Vec::new();
    for _ in 0..IO_ROUNDS_MAX {
        if bytes.is_empty() {
            break;
        }
        served
            .tls
            .read_tls(&mut bytes)
            .map_err(|error| format!("read_tls: {error}"))?;
        let Ok(state) = served.tls.process_new_packets() else {
            served.mode = Mode::Silent;
            return Ok(plain);
        };
        served.close_notify |= state.peer_has_closed();
    }
    let mut chunk = [0_u8; READ_CHUNK_BYTES];
    for _ in 0..IO_ROUNDS_MAX {
        match served.tls.reader().read(&mut chunk) {
            Ok(0) | Err(_) => break,
            Ok(read) => plain.extend_from_slice(&chunk[..read]),
        }
    }
    if plain.len() > REQUEST_BYTES_MAX {
        return Err("a request past its bound".to_owned());
    }
    Ok(plain)
}

fn begin(served: &mut Served) -> Result<(), String> {
    if !matches!(served.mode, Mode::Handshaking) || served.tls.is_handshaking() {
        return Ok(());
    }
    let h2 = served.tls.alpn_protocol() == Some(ALPN_H2);
    served.mode = match (h2, served.server) {
        (true, Server::Flood) => {
            served
                .tls
                .writer()
                .write_all(&flood())
                .map_err(|error| format!("write: {error}"))?;
            Mode::Silent
        }
        (true, kind) => Mode::Http2(Box::new(H2Side::new(kind))),
        (false, _) => Mode::Http1 {
            request: Vec::new(),
        },
    };
    Ok(())
}

fn serve(served: &mut Served, bytes: &[u8], records: &mut Records) -> Result<Vec<u8>, String> {
    let plain = take_in(served, bytes)?;
    begin(served)?;
    let mute = served.server == Server::Mute;
    match &mut served.mode {
        Mode::Handshaking | Mode::Silent => {}
        Mode::Http1 { request } => {
            request.extend_from_slice(&plain);
            for _ in 0..IO_ROUNDS_MAX {
                let Some(Answer { body, response }) = answer(request, served.server)? else {
                    break;
                };
                records.received.push(body.clone());
                if mute {
                    continue;
                }
                records.processed.push(body);
                served
                    .tls
                    .writer()
                    .write_all(&response)
                    .map_err(|error| format!("write: {error}"))?;
                if matches!(served.server, Server::UntilClose | Server::LengthThenClose) {
                    served.tls.send_close_notify();
                }
            }
        }
        Mode::Http2(side) => {
            served.goaway |= plain.get(3) == Some(&GOAWAY);
            let answer = side.drive(&plain, records);
            if mute && !records.received.is_empty() {
                return Ok(Vec::new());
            }
            served
                .tls
                .writer()
                .write_all(&answer)
                .map_err(|error| format!("write: {error}"))?;
        }
    }
    let mut out = Vec::new();
    for _ in 0..IO_ROUNDS_MAX {
        if !served.tls.wants_write() {
            break;
        }
        served
            .tls
            .write_tls(&mut out)
            .map_err(|error| format!("write_tls: {error}"))?;
    }
    Ok(out)
}

impl Peer for Rustls {
    fn roots(&self) -> Vec<Vec<u8>> {
        vec![ROOT.to_vec()]
    }

    fn host(&self) -> String {
        HOST.to_owned()
    }

    fn now_s(&self) -> u64 {
        NOW_S
    }

    fn accept(&mut self, conn: u32, server: Server, impostor: bool) {
        let offered_h2 = Arc::new(AtomicBool::new(false));
        let inner = &self.resolvers[usize::from(impostor)];
        let mut tls = ServerConnection::new(config(self.speaks, inner, server, &offered_h2))
            .expect("a server connection");
        tls.set_buffer_limit(None);
        self.records.insert(conn, Records::default());
        self.conns.insert(
            conn,
            Served {
                tls,
                server,
                mode: Mode::Handshaking,
                offered_h2,
                goaway: false,
                close_notify: false,
            },
        );
    }

    fn input(&mut self, conn: u32, bytes: &[u8]) -> Result<Vec<u8>, String> {
        let served = self
            .conns
            .get_mut(&conn)
            .ok_or("bytes for a closed connection")?;
        let records = self.records.entry(conn).or_default();
        let out = serve(served, bytes, records)?;
        if !served.tls.is_handshaking() {
            self.negotiated.insert(
                conn,
                Negotiated {
                    offered_h2: served.offered_h2.load(Ordering::Relaxed),
                    chose_h2: served.tls.alpn_protocol() == Some(ALPN_H2),
                    tls12: served.tls.protocol_version() == Some(ProtocolVersion::TLSv1_2),
                },
            );
        }
        Ok(out)
    }

    fn negotiated(&self, conn: u32) -> Option<Negotiated> {
        self.negotiated.get(&conn).copied()
    }

    fn received(&self, conn: u32) -> Vec<Vec<u8>> {
        self.records
            .get(&conn)
            .map(|records| records.received.clone())
            .unwrap_or_default()
    }

    fn processed(&self, conn: u32) -> Vec<Vec<u8>> {
        self.records
            .get(&conn)
            .map(|records| records.processed.clone())
            .unwrap_or_default()
    }

    fn said_goodbye(&self, conn: u32) -> bool {
        self.conns
            .get(&conn)
            .is_some_and(|served| served.goaway && served.close_notify)
    }

    fn close(&mut self, conn: u32) {
        self.conns.remove(&conn);
    }

    fn heap_bytes(&self) -> u64 {
        LIVE_BYTES.load(Ordering::Relaxed)
    }
}

fn run(seed: u64) -> Result<Burst, String> {
    judge_cut(seed, &mut Rustls::new(seed))?;
    judge_burst(seed, &mut Rustls::new(seed))
}

fn digest(burst: &Burst) -> u64 {
    match burst.verdict {
        Verdict::Pass { digest } | Verdict::Inconclusive { digest } => digest,
    }
}

#[test]
fn committed_burst_seeds_hold_replay_and_catch_every_canary() {
    let mut digests = Vec::new();
    for &seed in SEEDS {
        let first = run(seed).unwrap_or_else(|failure| panic!("{failure}"));
        let again = run(seed).unwrap_or_else(|failure| panic!("{failure}"));
        assert_eq!(
            digest(&first),
            digest(&again),
            "seed {seed} replayed differently"
        );
        println!("seed {seed}: {first:?}");
        digests.push(digest(&first));
    }
    digests.sort_unstable();
    digests.dedup();
    assert_eq!(digests.len(), SEEDS.len(), "the digest tells seeds apart");
    assert_ne!(
        BurstPlan::draw(1),
        BurstPlan::draw(2),
        "plans differ by seed"
    );
    let mut uncaught = Vec::new();
    for canary in PEER_CANARIES {
        arm(Some(canary.name));
        let caught = SEEDS.iter().find_map(|&seed| run(seed).err());
        arm(None);
        match caught {
            Some(failure) => println!("canary {}: caught, {failure}", canary.name),
            None => uncaught.push(canary.name),
        }
    }
    assert!(
        uncaught.is_empty(),
        "no committed seed catches {uncaught:?}"
    );
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds, SIM_CANARY arms a canary"]
fn hunt() {
    let from: u64 = std::env::var("SIM_FROM").map_or(0, |value| value.parse().expect("SIM_FROM"));
    let count: u64 =
        std::env::var("SIM_COUNT").map_or(256, |value| value.parse().expect("SIM_COUNT"));
    let canary = std::env::var("SIM_CANARY").ok();
    arm(canary.as_deref());
    let failures: Vec<String> = (from..from + count)
        .filter_map(|seed| {
            run(seed)
                .err()
                .map(|failure| format!("seed {seed}: {failure}"))
        })
        .collect();
    arm(None);
    println!("{count} seeds: {} failed", failures.len());
    assert!(failures.is_empty(), "{failures:#?}");
}
