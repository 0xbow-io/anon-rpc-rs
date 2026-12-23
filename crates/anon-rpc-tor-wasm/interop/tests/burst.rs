#![expect(
    clippy::disallowed_types,
    reason = "the counting allocator's live total is the test binary's one shared value, read between drops"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use anon_rpc_tor_wasm::sim::Verdict;
use anon_rpc_tor_wasm::sim::burst::{Burst, BurstPlan, Peer, judge_burst};
use anon_rpc_tor_wasm::sim::canary::{PEER_CANARIES, arm};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::sign::{CertifiedKey, SingleCertAndKey};
use rustls::{ServerConfig, ServerConnection};

const SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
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

struct Served {
    tls: ServerConnection,
    request: Vec<u8>,
}

struct Rustls {
    honest: Arc<ServerConfig>,
    impostor: Arc<ServerConfig>,
    conns: BTreeMap<u32, Served>,
}

fn presenting(key: Vec<u8>) -> Arc<ServerConfig> {
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key));
    let signing = provider
        .key_provider
        .load_private_key(key)
        .expect("a signing key");
    let certs = vec![CertificateDer::from(LEAF.to_vec())];
    let resolver = SingleCertAndKey::from(CertifiedKey::new(certs, signing));
    let mut config = ServerConfig::builder_with_provider(provider)
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("the versions")
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(resolver));
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    config.send_tls13_tickets = 0;
    Arc::new(config)
}

impl Rustls {
    fn new() -> Self {
        let mut impostor = ED25519_PKCS8_PREFIX.to_vec();
        impostor.extend_from_slice(&IMPOSTOR_SEED);
        Self {
            honest: presenting(LEAF_KEY.to_vec()),
            impostor: presenting(impostor),
            conns: BTreeMap::new(),
        }
    }
}

fn answer(request: &mut Vec<u8>) -> Result<Option<Vec<u8>>, String> {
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
    let mut response =
        format!("HTTP/1.1 200 OK\r\ncontent-length: {}\r\n\r\n", body.len()).into_bytes();
    response.extend_from_slice(&body);
    Ok(Some(response))
}

fn serve(served: &mut Served, mut bytes: &[u8]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    for _ in 0..IO_ROUNDS_MAX {
        if bytes.is_empty() {
            break;
        }
        served
            .tls
            .read_tls(&mut bytes)
            .map_err(|error| format!("read_tls: {error}"))?;
        if served.tls.process_new_packets().is_err() {
            served
                .tls
                .write_tls(&mut out)
                .map_err(|error| format!("write_tls: {error}"))?;
            return Ok(out);
        }
    }
    let mut chunk = [0_u8; READ_CHUNK_BYTES];
    for _ in 0..IO_ROUNDS_MAX {
        match served.tls.reader().read(&mut chunk) {
            Ok(0) | Err(_) => break,
            Ok(read) => served.request.extend_from_slice(&chunk[..read]),
        }
    }
    if served.request.len() > REQUEST_BYTES_MAX {
        return Err("a request past its bound".to_owned());
    }
    while let Some(response) = answer(&mut served.request)? {
        served
            .tls
            .writer()
            .write_all(&response)
            .map_err(|error| format!("write: {error}"))?;
    }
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

    fn accept(&mut self, conn: u32, impostor: bool) {
        let config = if impostor {
            &self.impostor
        } else {
            &self.honest
        };
        let tls = ServerConnection::new(Arc::clone(config)).expect("a server connection");
        self.conns.insert(
            conn,
            Served {
                tls,
                request: Vec::new(),
            },
        );
    }

    fn input(&mut self, conn: u32, bytes: &[u8]) -> Result<Vec<u8>, String> {
        let served = self
            .conns
            .get_mut(&conn)
            .ok_or("bytes for a closed connection")?;
        serve(served, bytes)
    }

    fn close(&mut self, conn: u32) {
        self.conns.remove(&conn);
    }

    fn heap_bytes(&self) -> u64 {
        LIVE_BYTES.load(Ordering::Relaxed)
    }
}

fn run(seed: u64) -> Result<Burst, String> {
    judge_burst(seed, &mut Rustls::new())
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
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds"]
fn hunt() {
    let from: u64 = std::env::var("SIM_FROM").map_or(0, |value| value.parse().expect("SIM_FROM"));
    let count: u64 =
        std::env::var("SIM_COUNT").map_or(256, |value| value.parse().expect("SIM_COUNT"));
    let failures: Vec<String> = (from..from + count)
        .filter_map(|seed| run(seed).err())
        .collect();
    println!("{count} seeds: {} failed", failures.len());
    assert!(failures.is_empty(), "{failures:#?}");
}
