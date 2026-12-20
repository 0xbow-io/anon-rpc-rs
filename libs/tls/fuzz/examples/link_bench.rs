#![deny(
    unsafe_op_in_unsafe_fn,
    clippy::undocumented_unsafe_blocks,
    clippy::multiple_unsafe_ops_per_block,
    clippy::missing_safety_doc
)]

use std::hint::black_box;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Command, ExitCode};
use std::sync::Arc;
use std::time::Instant;

use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::client::{Resumption, WebPkiServerVerifier};
use rustls::crypto::aws_lc_rs::{cipher_suite as cs, default_provider, kx_group as kx};
use rustls::crypto::{CryptoProvider, WebPkiSupportedAlgorithms};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName, UnixTime};
use rustls::time_provider::TimeProvider;
use rustls::{
    ClientConfig, ClientConnection, DigitallySignedStruct, RootCertStore, ServerConfig,
    ServerConnection, SignatureScheme, SupportedCipherSuite, SupportedProtocolVersion,
};
use tls_client::prf::PrfProvider;
use tls_client::roots::Roots;
use tls_client::{LinkClient, LinkConfig, LinkVerifier};
use tls_client_aws_lc::AwsLc;
use tls_testkit::{Chain, KeyKind, NOW};

const HOST: &str = "www.q7xk2mfa0bz3e.net";
const RECORD: usize = 16_384;
const MAX_PASSES: usize = 32;
const HANDSHAKE_ITERS: u64 = 1_000;
const RECORD_ITERS: u64 = 20_000;
const DEFAULT_REPS: u32 = 5;
const MAX_REPS: u32 = 20;
const IMPLS: [&str; 3] = ["ours", "floor", "rustls"];
const NOW_UNIX_S: u64 = 1_796_817_600;
const OPS: [&str; 12] = [
    "web-handshake-12",
    "web-handshake-13",
    "web-handshake-13-new",
    "client-13",
    "hello",
    "prf",
    "handshake-13",
    "handshake-12",
    "send-12-aes128gcm",
    "recv-12-aes128gcm",
    "send-12-chacha20poly1305",
    "recv-12-chacha20poly1305",
];
const USAGE: &str = "usage: link_bench [--reps R] [IMPL:OP...]\n       link_bench run <ours|floor|rustls> <op> <iterations>\n  op: web-handshake-12 web-handshake-13 web-handshake-13-new (ours and floor only) client-13 (ours and floor only) hello prf handshake-13 handshake-12 send-12-<suite> recv-12-<suite>\n  suite: aes128gcm chacha20poly1305";
const ONLY_OURS: [&str; 2] = ["client-13", "web-handshake-13-new"];

static TLS12: &[&SupportedProtocolVersion] = &[&rustls::version::TLS12];
static TLS13: &[&SupportedProtocolVersion] = &[&rustls::version::TLS13];
static BOTH: &[&SupportedProtocolVersion] = &[&rustls::version::TLS13, &rustls::version::TLS12];

#[expect(
    unsafe_code,
    reason = "counting the heap needs a global allocator, an unsafe trait; it forwards to System"
)]
mod counting {
    use std::alloc::{GlobalAlloc, Layout, System};
    #[expect(
        clippy::disallowed_types,
        reason = "a global allocator keeps its counts in statics"
    )]
    use std::sync::atomic::{AtomicU64, Ordering};

    #[expect(
        clippy::disallowed_types,
        reason = "a global allocator keeps its counts in statics"
    )]
    static ALLOCATIONS: AtomicU64 = AtomicU64::new(0);
    #[expect(
        clippy::disallowed_types,
        reason = "a global allocator keeps its counts in statics"
    )]
    static BYTES: AtomicU64 = AtomicU64::new(0);
    #[expect(
        clippy::disallowed_types,
        reason = "a global allocator keeps its counts in statics"
    )]
    static LIVE: AtomicU64 = AtomicU64::new(0);
    #[expect(
        clippy::disallowed_types,
        reason = "a global allocator keeps its counts in statics"
    )]
    static PEAK: AtomicU64 = AtomicU64::new(0);

    pub(crate) struct Totals {
        pub(crate) allocations: u64,
        pub(crate) bytes: u64,
        pub(crate) live: u64,
        pub(crate) peak: u64,
    }

    pub(crate) fn totals() -> Totals {
        Totals {
            allocations: ALLOCATIONS.load(Ordering::Relaxed),
            bytes: BYTES.load(Ordering::Relaxed),
            live: LIVE.load(Ordering::Relaxed),
            peak: PEAK.load(Ordering::Relaxed),
        }
    }

    pub(crate) fn reset_peak() {
        PEAK.store(LIVE.load(Ordering::Relaxed), Ordering::Relaxed);
    }

    fn grew(by: usize) {
        let by = by as u64;
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        BYTES.fetch_add(by, Ordering::Relaxed);
        let live = LIVE.fetch_add(by, Ordering::Relaxed) + by;
        PEAK.fetch_max(live, Ordering::Relaxed);
    }

    struct Counting;

    // SAFETY: every method forwards its arguments unchanged to `System`, which upholds
    // `GlobalAlloc`'s contract; the counters only count.
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            grew(layout.size());
            // SAFETY: the caller's contract for `alloc` is `System`'s.
            unsafe { System.alloc(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            LIVE.fetch_sub(layout.size() as u64, Ordering::Relaxed);
            // SAFETY: `ptr` came from `alloc` or `realloc` above, so from `System`, with `layout`.
            unsafe { System.dealloc(ptr, layout) }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            LIVE.fetch_sub(layout.size() as u64, Ordering::Relaxed);
            grew(new_size);
            // SAFETY: `ptr` came from `System` with `layout`, and the caller's contract is
            // `System`'s.
            unsafe { System.realloc(ptr, layout, new_size) }
        }
    }

    #[global_allocator]
    static GLOBAL: Counting = Counting;
}

#[derive(Debug)]
struct AnyCertificate(WebPkiSupportedAlgorithms);

impl ServerCertVerifier for AnyCertificate {
    fn verify_server_cert(
        &self,
        _end_entity: &CertificateDer<'_>,
        _intermediates: &[CertificateDer<'_>],
        _server_name: &ServerName<'_>,
        _ocsp_response: &[u8],
        _now: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls12_signature(message, cert, dss, &self.0)
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls13_signature(message, cert, dss, &self.0)
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.0.supported_schemes()
    }
}

fn link_provider() -> CryptoProvider {
    let mut p = default_provider();
    p.cipher_suites = vec![
        cs::TLS13_AES_256_GCM_SHA384,
        cs::TLS13_AES_128_GCM_SHA256,
        cs::TLS13_CHACHA20_POLY1305_SHA256,
        cs::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
        cs::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
        cs::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
        cs::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
        cs::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
        cs::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
    ];
    p.kx_groups = vec![kx::X25519, kx::SECP256R1, kx::SECP384R1];
    p
}

struct Setup {
    server: Arc<ServerConfig>,
    client: Arc<ClientConfig>,
    roots: Option<Arc<Roots>>,
}

#[derive(Debug)]
struct Fixed;

impl TimeProvider for Fixed {
    fn current_time(&self) -> Option<UnixTime> {
        Some(UnixTime::since_unix_epoch(std::time::Duration::from_secs(
            NOW_UNIX_S,
        )))
    }
}

fn web_server(
    chain: &Chain,
    versions: &'static [&'static SupportedProtocolVersion],
    suite: SupportedCipherSuite,
) -> ServerConfig {
    let mut sp = default_provider();
    sp.cipher_suites = vec![suite];
    sp.kx_groups = vec![kx::X25519];
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(chain.leaf_key.pkcs8.clone()));
    let certs = vec![
        CertificateDer::from(chain.leaf.clone()),
        CertificateDer::from(chain.intermediate.clone()),
    ];
    let mut server = ServerConfig::builder_with_provider(Arc::new(sp))
        .with_protocol_versions(versions)
        .expect("versions")
        .with_no_client_auth()
        .with_single_cert(certs, key)
        .expect("the key loads");
    server.send_tls13_tickets = 0;
    server
}

impl Setup {
    fn web(
        versions: &'static [&'static SupportedProtocolVersion],
        suite: SupportedCipherSuite,
    ) -> Self {
        let chain = Chain::generate(KeyKind::EcdsaP256, KeyKind::EcdsaP256, HOST);
        let server = web_server(&chain, versions, suite);
        let cp = Arc::new(link_provider());
        let mut store = RootCertStore::empty();
        store
            .add(CertificateDer::from(chain.root.clone()))
            .expect("the root loads");
        let verifier = WebPkiServerVerifier::builder_with_provider(Arc::new(store), cp.clone())
            .build()
            .expect("the verifier builds");
        let mut client = ClientConfig::builder_with_details(cp, Arc::new(Fixed))
            .with_protocol_versions(BOTH)
            .expect("versions")
            .with_webpki_verifier(verifier)
            .with_no_client_auth();
        client.resumption = Resumption::disabled();
        let mut roots = Roots::new();
        roots.add(chain.root).expect("the root loads");
        Self {
            server: Arc::new(server),
            client: Arc::new(client),
            roots: Some(Arc::new(roots)),
        }
    }

    fn new(
        versions: &'static [&'static SupportedProtocolVersion],
        suite: SupportedCipherSuite,
    ) -> Self {
        let chain = Chain::generate(KeyKind::EcdsaP256, KeyKind::EcdsaP256, HOST);
        let mut sp = default_provider();
        sp.cipher_suites = vec![suite];
        sp.kx_groups = vec![kx::X25519];
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(chain.leaf_key.pkcs8.clone()));
        let mut server = ServerConfig::builder_with_provider(Arc::new(sp))
            .with_protocol_versions(versions)
            .expect("versions")
            .with_no_client_auth()
            .with_single_cert(vec![CertificateDer::from(chain.leaf.clone())], key)
            .expect("the key loads");
        server.send_tls13_tickets = 0;
        let cp = link_provider();
        let algorithms = cp.signature_verification_algorithms;
        let mut client = ClientConfig::builder_with_provider(Arc::new(cp))
            .with_protocol_versions(BOTH)
            .expect("versions")
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(AnyCertificate(algorithms)))
            .with_no_client_auth();
        client.resumption = Resumption::disabled();
        Self {
            server: Arc::new(server),
            client: Arc::new(client),
            roots: None,
        }
    }
}

fn link_connect<'c, P: PrfProvider>(
    provider: &'c P,
    setup: &Setup,
    wire: &mut Vec<u8>,
) -> (LinkClient<'c, P, LinkVerifier>, ServerConnection) {
    let config = LinkConfig {
        verifier: LinkVerifier::new(),
        time: NOW,
    };
    let mut client = LinkClient::new(provider, config, HOST.as_bytes()).expect("the client starts");
    let mut server = ServerConnection::new(setup.server.clone()).expect("server");
    // Bound: MAX_PASSES flights each way.
    for _ in 0..MAX_PASSES {
        while !client.output().is_empty() {
            let n = server
                .read_tls(&mut client.output())
                .expect("the server reads");
            client.consume_output(n);
            server.process_new_packets().expect("the server accepts");
        }
        wire.clear();
        while server.wants_write() {
            server.write_tls(wire).expect("writes to a vector");
        }
        let mut at = 0;
        // Bound: each pass takes at least one octet of the flight.
        while at < wire.len() {
            at += client.input(&wire[at..]).expect("the client accepts");
        }
        if client.is_connected() && !server.is_handshaking() && client.output().is_empty() {
            return (client, server);
        }
    }
    panic!("the handshake didn't finish in {MAX_PASSES} passes");
}

fn sdk_connect<P: PrfProvider>(provider: &P, setup: &Setup, wire: &mut Vec<u8>) {
    let suites = [
        tls_client::CipherSuite::Aes256GcmSha384,
        tls_client::CipherSuite::Aes128GcmSha256,
        tls_client::CipherSuite::ChaCha20Poly1305Sha256,
    ];
    let groups = [
        tls_client::NamedGroup::X25519,
        tls_client::NamedGroup::Secp256r1,
        tls_client::NamedGroup::Secp384r1,
    ];
    let config = tls_client::Config {
        cipher_suites: &suites,
        groups: &groups,
        key_shares: &groups[..1],
        alpn: &[],
        verifier: LinkVerifier::new(),
        time: NOW,
    };
    let name = tls_client::ServerName::Dns(HOST.as_bytes());
    let mut client = tls_client::Client::new(provider, config, name, None).expect("client");
    let mut server = ServerConnection::new(setup.server.clone()).expect("server");
    // Bound: MAX_PASSES flights each way.
    for _ in 0..MAX_PASSES {
        while !client.output().is_empty() {
            let n = server
                .read_tls(&mut client.output())
                .expect("the server reads");
            client.consume_output(n);
            server.process_new_packets().expect("the server accepts");
        }
        wire.clear();
        while server.wants_write() {
            server.write_tls(wire).expect("writes to a vector");
        }
        let mut at = 0;
        // Bound: each pass takes at least one octet of the flight.
        while at < wire.len() {
            at += client.input(&wire[at..]).expect("the client accepts");
        }
        if client.is_connected() && !server.is_handshaking() && client.output().is_empty() {
            black_box((client, server));
            return;
        }
    }
    panic!("the handshake didn't finish in {MAX_PASSES} passes");
}

fn web_connect<P: PrfProvider>(provider: &P, setup: &Setup, wire: &mut Vec<u8>, dual: bool) {
    let suites = tls_client::CipherSuite::ALL;
    let groups = [
        tls_client::NamedGroup::X25519,
        tls_client::NamedGroup::Secp256r1,
        tls_client::NamedGroup::Secp384r1,
    ];
    let roots = setup.roots.as_ref().expect("a web setup");
    let config = tls_client::Config {
        cipher_suites: &suites,
        groups: &groups,
        key_shares: &groups[..1],
        alpn: &[],
        verifier: Arc::clone(roots),
        time: NOW,
    };
    let name = tls_client::ServerName::Dns(HOST.as_bytes());
    let mut client = if dual {
        tls_client::Client::with_tls12(provider, config, name, None)
    } else {
        tls_client::Client::new(provider, config, name, None)
    }
    .expect("client");
    let mut server = ServerConnection::new(setup.server.clone()).expect("server");
    // Bound: MAX_PASSES flights each way.
    for _ in 0..MAX_PASSES {
        while !client.output().is_empty() {
            let n = server
                .read_tls(&mut client.output())
                .expect("the server reads");
            client.consume_output(n);
            server.process_new_packets().expect("the server accepts");
        }
        wire.clear();
        while server.wants_write() {
            server.write_tls(wire).expect("writes to a vector");
        }
        let mut at = 0;
        // Bound: each pass takes at least one octet of the flight.
        while at < wire.len() {
            at += client.input(&wire[at..]).expect("the client accepts");
        }
        if client.is_connected() && !server.is_handshaking() && client.output().is_empty() {
            black_box((client, server));
            return;
        }
    }
    panic!("the handshake didn't finish in {MAX_PASSES} passes");
}

fn rustls_connect(setup: &Setup, wire: &mut Vec<u8>) -> (ClientConnection, ServerConnection) {
    let name = ServerName::try_from(HOST).expect("a DNS name");
    let mut client = ClientConnection::new(setup.client.clone(), name).expect("client");
    let mut server = ServerConnection::new(setup.server.clone()).expect("server");
    // Bound: MAX_PASSES flights each way.
    for _ in 0..MAX_PASSES {
        wire.clear();
        while client.wants_write() {
            client.write_tls(wire).expect("writes to a vector");
        }
        let mut rest = &wire[..];
        // Bound: each pass takes at least one octet of the flight.
        while !rest.is_empty() {
            server.read_tls(&mut rest).expect("the server reads");
            server.process_new_packets().expect("the server accepts");
        }
        wire.clear();
        while server.wants_write() {
            server.write_tls(wire).expect("writes to a vector");
        }
        let mut rest = &wire[..];
        // Bound: each pass takes at least one octet of the flight.
        while !rest.is_empty() {
            client.read_tls(&mut rest).expect("the client reads");
            client.process_new_packets().expect("the client accepts");
        }
        if !client.is_handshaking() && !server.is_handshaking() && !client.wants_write() {
            if setup.roots.is_none() {
                let leaf = client.peer_certificates().expect("a chain")[0].as_ref();
                black_box(aws_lc_rs::digest::digest(&aws_lc_rs::digest::SHA256, leaf));
            }
            return (client, server);
        }
    }
    panic!("the handshake didn't finish in {MAX_PASSES} passes");
}

fn server_record(server: &mut ServerConnection, data: &[u8], wire: &mut Vec<u8>) {
    server.writer().write_all(data).expect("the server writes");
    wire.clear();
    server.write_tls(wire).expect("writes to a vector");
}

fn ours<P: PrfProvider>(provider: &P, setup: &Setup, op: &str, iterations: u64) {
    #[expect(
        clippy::disallowed_methods,
        reason = "two records, reserved before the measured loop"
    )]
    let mut wire = Vec::with_capacity(2 * RECORD + 4_096);
    if op == "hello" {
        for _ in 0..iterations {
            let config = LinkConfig {
                verifier: LinkVerifier::new(),
                time: NOW,
            };
            let client = LinkClient::new(provider, config, HOST.as_bytes()).expect("starts");
            black_box(client.output());
        }
        return;
    }
    if op == "client-13" {
        for _ in 0..iterations {
            sdk_connect(provider, setup, &mut wire);
        }
        return;
    }
    if op.starts_with("web-") {
        let dual = op != "web-handshake-13-new";
        for _ in 0..iterations {
            web_connect(provider, setup, &mut wire, dual);
        }
        return;
    }
    if op.starts_with("handshake") {
        for _ in 0..iterations {
            black_box(link_connect(provider, setup, &mut wire));
        }
        return;
    }
    let (mut client, mut server) = link_connect(provider, setup, &mut wire);
    let data = vec![0x5au8; RECORD];
    let mut read = vec![0u8; RECORD];
    for _ in 0..iterations {
        if op.starts_with("send") {
            assert_eq!(client.write(black_box(&data)).expect("writes"), RECORD);
            let len = client.output().len();
            black_box(client.output());
            client.consume_output(len);
        } else {
            server_record(&mut server, &data, &mut wire);
            let mut at = 0;
            // Bound: each pass takes at least one octet of the record.
            while at < wire.len() {
                at += client.input(&wire[at..]).expect("opens");
            }
            let mut got = 0;
            // Bound: MAX_PASSES reads of one record.
            for _ in 0..MAX_PASSES {
                if got == RECORD {
                    break;
                }
                got += client.read(&mut read[got..]).expect("reads");
            }
            assert_eq!(got, RECORD);
        }
    }
}

fn theirs(setup: &Setup, op: &str, iterations: u64) {
    #[expect(
        clippy::disallowed_methods,
        reason = "two records, reserved before the measured loop"
    )]
    let mut wire = Vec::with_capacity(2 * RECORD + 4_096);
    if op == "hello" {
        let name = ServerName::try_from(HOST).expect("a DNS name");
        for _ in 0..iterations {
            let mut client =
                ClientConnection::new(setup.client.clone(), name.clone()).expect("client");
            wire.clear();
            client.write_tls(&mut wire).expect("writes to a vector");
            black_box(&wire);
        }
        return;
    }
    if op.contains("handshake") {
        for _ in 0..iterations {
            black_box(rustls_connect(setup, &mut wire));
        }
        return;
    }
    let (mut client, mut server) = rustls_connect(setup, &mut wire);
    let data = vec![0x5au8; RECORD];
    let mut read = vec![0u8; RECORD];
    for _ in 0..iterations {
        if op.starts_with("send") {
            client.writer().write_all(black_box(&data)).expect("writes");
            client
                .write_tls(&mut std::io::sink())
                .expect("drops the record");
        } else {
            server_record(&mut server, &data, &mut wire);
            let mut rest = &wire[..];
            // Bound: each pass takes at least one octet of the record.
            while !rest.is_empty() {
                client.read_tls(&mut rest).expect("reads");
                client.process_new_packets().expect("opens");
            }
            client.reader().read_exact(&mut read).expect("reads");
        }
    }
}

fn prf_ours<P: PrfProvider>(p: &P, iterations: u64) {
    use tls_client::prf;
    use tls_client::suite::HashAlg;
    let (secret, hash) = ([7u8; 32], [9u8; 32]);
    let mut block = [0u8; 40];
    for _ in 0..iterations {
        let master = prf::extended_master_secret(p, HashAlg::Sha256, black_box(&secret), &hash);
        prf::key_block(p, HashAlg::Sha256, &master, &[1; 32], &[2; 32], &mut block)
            .expect("in bounds");
        let c = prf::verify_data(p, HashAlg::Sha256, &master, prf::CLIENT_FINISHED, &hash);
        let s = prf::verify_data(p, HashAlg::Sha256, &master, prf::SERVER_FINISHED, &hash);
        black_box((block, c, s));
    }
}

fn prf_theirs(iterations: u64) {
    use aws_lc_rs::tls_prf::{P_SHA256, Secret};
    let (secret, hash) = ([7u8; 32], [9u8; 32]);
    let mut seed = [0u8; 64];
    for _ in 0..iterations {
        let derive = |key: &[u8], label: &[u8], seed: &[u8], n: usize| {
            let mut out = [0u8; 48];
            let s = Secret::new(&P_SHA256, key).expect("a secret");
            let d = s.derive(label, seed, n).expect("derives");
            out[..n].copy_from_slice(d.as_ref());
            out
        };
        let master = derive(black_box(&secret), b"extended master secret", &hash, 48);
        seed[..32].copy_from_slice(&[1; 32]);
        seed[32..].copy_from_slice(&[2; 32]);
        let block = derive(&master, b"key expansion", &seed, 40);
        let c = derive(&master, b"client finished", &hash, 12);
        let s = derive(&master, b"server finished", &hash, 12);
        black_box((block, c, s));
    }
}

fn setup_for(op: &str) -> Option<Setup> {
    let (versions, suite) = match op {
        "web-handshake-12" => {
            return Some(Setup::web(
                TLS12,
                cs::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
            ));
        }
        "web-handshake-13" | "web-handshake-13-new" => {
            return Some(Setup::web(TLS13, cs::TLS13_AES_128_GCM_SHA256));
        }
        "handshake-13" | "hello" | "client-13" => (TLS13, cs::TLS13_AES_128_GCM_SHA256),
        "handshake-12" => (TLS12, cs::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256),
        _ => match op.rsplit_once('-')?.1 {
            "aes128gcm" => (TLS12, cs::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256),
            "chacha20poly1305" => (TLS12, cs::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256),
            _ => return None,
        },
    };
    OPS.contains(&op).then(|| Setup::new(versions, suite))
}

fn run_case(imp: &str, op: &str, iterations: u64) -> ExitCode {
    let setup = setup_for(op);
    if (setup.is_none() && op != "prf") || (imp == "rustls" && ONLY_OURS.contains(&op)) {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    }
    counting::reset_peak();
    let before = counting::totals();
    #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
    let start = Instant::now();
    match (imp, &setup) {
        ("ours", None) => prf_ours(&AwsLc, iterations),
        ("floor", None) => prf_ours(&tls_testkit::FLOOR, iterations),
        (_, None) => prf_theirs(iterations),
        ("ours", Some(setup)) => ours(&AwsLc, setup, op, iterations),
        ("floor", Some(setup)) => ours(&tls_testkit::FLOOR, setup, op, iterations),
        (_, Some(setup)) => theirs(setup, op, iterations),
    }
    let elapsed = start.elapsed().as_nanos();
    println!("wall_ns {elapsed}");
    let after = counting::totals();
    println!(
        "heap_allocations {}",
        after.allocations - before.allocations
    );
    println!("heap_bytes {}", after.bytes - before.bytes);
    println!("peak_heap {}", after.peak - before.live);
    ExitCode::SUCCESS
}

#[derive(Clone, Copy)]
struct Counts {
    instructions: u64,
    cycles: u64,
    wall_ns: u64,
    allocations: u64,
    bytes: u64,
    peak_heap: u64,
}

impl Counts {
    fn least(self, o: Self) -> Self {
        Self {
            instructions: self.instructions.min(o.instructions),
            cycles: self.cycles.min(o.cycles),
            wall_ns: self.wall_ns.min(o.wall_ns),
            allocations: self.allocations.min(o.allocations),
            bytes: self.bytes.min(o.bytes),
            peak_heap: self.peak_heap.min(o.peak_heap),
        }
    }
}

fn field(text: &str, key: &str, suffix: bool) -> u64 {
    text.lines()
        .find_map(|line| {
            let line = line.trim();
            let v = if suffix {
                line.strip_suffix(key)
            } else {
                line.strip_prefix(key)
            };
            v?.trim().parse().ok()
        })
        .unwrap_or_else(|| panic!("no {key} in: {text}"))
}

fn sample(exe: &Path, imp: &str, op: &str, iterations: u64) -> Counts {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(exe)
        .args(["run", imp, op, &iterations.to_string()])
        .output()
        .expect("/usr/bin/time runs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{imp} {op} failed: {stderr}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    Counts {
        instructions: field(&stderr, "instructions retired", true),
        cycles: field(&stderr, "cycles elapsed", true),
        wall_ns: field(&stdout, "wall_ns ", false),
        allocations: field(&stdout, "heap_allocations ", false),
        bytes: field(&stdout, "heap_bytes ", false),
        peak_heap: field(&stdout, "peak_heap ", false),
    }
}

fn measure(exe: &Path, imp: &str, op: &str, reps: u32) {
    let iterations = if op.contains("handshake") {
        HANDSHAKE_ITERS
    } else {
        RECORD_ITERS
    };
    let (mut base, mut full) = (None::<Counts>, None::<Counts>);
    for _ in 0..reps {
        let b = sample(exe, imp, op, 0);
        let f = sample(exe, imp, op, iterations);
        base = Some(base.map_or(b, |old| old.least(b)));
        full = Some(full.map_or(f, |old| old.least(f)));
    }
    let (b, f) = (base.expect("one repetition"), full.expect("one repetition"));
    let per = |f: u64, b: u64| f.saturating_sub(b) / iterations;
    let wall = per(f.wall_ns, b.wall_ns);
    let rate = if op.starts_with("send") || op.starts_with("recv") {
        format!("{} MB/s", RECORD as u64 * 1_000 / wall.max(1))
    } else {
        format!("{} /s", 1_000_000_000 / wall.max(1))
    };
    println!(
        "| {imp} | {op} | {wall} | {rate} | {} | {} | {} | {} | {} |",
        per(f.instructions, b.instructions),
        per(f.cycles, b.cycles),
        per(f.allocations, b.allocations),
        per(f.bytes, b.bytes),
        f.peak_heap,
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [run, imp, op, n] = args.as_slice()
        && run == "run"
    {
        if let (true, Ok(n)) = (IMPLS.contains(&imp.as_str()), n.parse::<u64>()) {
            return run_case(imp, op, n);
        }
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    }
    let mut reps = DEFAULT_REPS;
    let mut cases = Vec::new();
    let mut rest = args.iter();
    // Bound: one pass per argument.
    while let Some(arg) = rest.next() {
        if arg == "--reps" {
            reps = rest.next().and_then(|v| v.parse().ok()).unwrap_or(0);
        } else {
            cases.push(arg.clone());
        }
    }
    if !(1..=MAX_REPS).contains(&reps) {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    }
    if cases.is_empty() {
        cases = OPS
            .iter()
            .flat_map(|op| IMPLS.iter().map(move |imp| format!("{imp}:{op}")))
            .filter(|case| !ONLY_OURS.iter().any(|op| *case == format!("rustls:{op}")))
            .collect();
    }
    let exe = std::env::current_exe().expect("the current executable");
    println!(
        "| client | op | wall ns/op | rate | instructions/op | cycles/op | heap allocations/op | heap bytes/op | peak heap bytes |"
    );
    println!("|---|---|---:|---:|---:|---:|---:|---:|---:|");
    for case in &cases {
        let Some((imp, op)) = case.split_once(':') else {
            eprintln!("{USAGE}");
            return ExitCode::FAILURE;
        };
        measure(&exe, imp, op, reps);
    }
    ExitCode::SUCCESS
}
