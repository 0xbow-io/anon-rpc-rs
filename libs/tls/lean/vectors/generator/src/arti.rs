use std::fmt::Write as _;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;

use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::client::Resumption;
use rustls::crypto::{
    verify_tls12_signature, verify_tls13_signature, CryptoProvider, GetRandomFailed, SecureRandom,
    WebPkiSupportedAlgorithms,
};
use rustls::pki_types::{CertificateDer, ServerName, UnixTime};
use rustls::{
    ClientConfig, ClientConnection, DigitallySignedStruct, Error, ServerConfig, ServerConnection,
    SignatureScheme,
};

use crate::cert;

pub const HOSTNAME: &str = "www.tlsvectorsartilink.net";

const SAMPLES: usize = 8;

const RECORD_LIMIT: usize = 1 << 16;

#[derive(Debug)]
struct Verifier(WebPkiSupportedAlgorithms);

impl ServerCertVerifier for Verifier {
    fn verify_server_cert(
        &self,
        _end_entity: &CertificateDer<'_>,
        _roots: &[CertificateDer<'_>],
        _server_name: &ServerName<'_>,
        _ocsp_response: &[u8],
        _now: UnixTime,
    ) -> Result<ServerCertVerified, Error> {
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        verify_tls12_signature(message, cert, dss, &self.0)
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        verify_tls13_signature(message, cert, dss, &self.0)
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.0.supported_schemes()
    }
}

fn arti_config() -> Arc<ClientConfig> {
    let _ = CryptoProvider::install_default(rustls::crypto::ring::default_provider());
    let algorithms = CryptoProvider::get_default()
        .expect("the ring provider is installed")
        .signature_verification_algorithms;
    let mut config = ClientConfig::builder()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(Verifier(algorithms)))
        .with_no_client_auth();
    config.resumption = Resumption::disabled();
    Arc::new(config)
}

static FORCED_SEED: AtomicU32 = AtomicU32::new(0);

#[derive(Debug)]
struct ForcedSeed;

impl SecureRandom for ForcedSeed {
    fn fill(&self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        if buf.len() == 2 {
            let seed = u16::try_from(FORCED_SEED.load(Ordering::SeqCst)).expect("a u16");
            buf.copy_from_slice(&seed.to_be_bytes());
            return Ok(());
        }
        rustls::crypto::ring::default_provider()
            .secure_random
            .fill(buf)
    }
}

static FORCED: ForcedSeed = ForcedSeed;

fn forced_config() -> Arc<ClientConfig> {
    let provider = CryptoProvider {
        secure_random: &FORCED,
        ..rustls::crypto::ring::default_provider()
    };
    let algorithms = provider.signature_verification_algorithms;
    let mut config = ClientConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(rustls::DEFAULT_VERSIONS)
        .expect("the default versions")
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(Verifier(algorithms)))
        .with_no_client_auth();
    config.resumption = Resumption::disabled();
    Arc::new(config)
}

fn every_seed(reference: &[u8]) -> String {
    let config = forced_config();
    let expected = canonical(reference, &fields(reference));
    let mut digest = ring::digest::Context::new(&ring::digest::SHA256);
    for seed in 0..=u16::MAX {
        FORCED_SEED.store(u32::from(seed), Ordering::SeqCst);
        let name = ServerName::try_from(HOSTNAME).expect("server name");
        let mut conn = ClientConnection::new(config.clone(), name).expect("client");
        let record = drain_client(&mut conn);
        assert_eq!(
            canonical(&record, &fields(&record)),
            expected,
            "seed {seed}: Arti's hello"
        );
        for (t, _) in extensions(&record) {
            digest.update(&t.to_be_bytes());
        }
    }
    crate::hex(digest.finish().as_ref())
}

fn read_record(sock: &mut TcpStream) -> Vec<u8> {
    let mut header = [0u8; 5];
    sock.read_exact(&mut header).expect("record header");
    let len = usize::from(u16::from_be_bytes([header[3], header[4]]));
    assert!(len <= RECORD_LIMIT, "a record within the limit");
    let mut record = header.to_vec();
    record.resize(5 + len, 0);
    sock.read_exact(&mut record[5..]).expect("record body");
    record
}

fn capture_first() -> Vec<u8> {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let addr = listener.local_addr().expect("addr");
    let config = arti_config();
    let client = std::thread::spawn(move || {
        let name = ServerName::try_from(HOSTNAME).expect("server name");
        let conn = ClientConnection::new(config, name).expect("client");
        let sock = TcpStream::connect(addr).expect("connect");
        let mut tls = rustls::StreamOwned::new(conn, sock);
        let _ = tls.flush();
    });
    let (mut sock, _) = listener.accept().expect("accept");
    let record = read_record(&mut sock);
    drop(sock);
    client.join().expect("client thread");
    record
}

fn retry_server() -> Arc<ServerConfig> {
    let id = cert::Identity::new();
    let mut provider = rustls::crypto::ring::default_provider();
    provider
        .kx_groups
        .retain(|g| g.name() == rustls::NamedGroup::secp256r1);
    Arc::new(
        ServerConfig::builder_with_provider(Arc::new(provider))
            .with_protocol_versions(&[&rustls::version::TLS13])
            .expect("TLS 1.3")
            .with_no_client_auth()
            .with_cert_resolver(Arc::new(cert::Resolver(id.certified_key()))),
    )
}

fn drain_client(c: &mut ClientConnection) -> Vec<u8> {
    let mut out = Vec::new();
    while c.wants_write() {
        c.write_tls(&mut out).expect("write to a Vec");
    }
    out
}

fn split_retry(flight: &[u8]) -> Vec<u8> {
    const CCS: [u8; 6] = [20, 3, 3, 0, 1, 1];
    assert_eq!(
        &flight[..CCS.len()],
        &CCS,
        "a compatibility change_cipher_spec first"
    );
    let record = &flight[CCS.len()..];
    assert_eq!(record[0], 22, "then the second ClientHello");
    assert_eq!(5 + u16_at(record, 3), record.len(), "in one record");
    record.to_vec()
}

fn capture_retry() -> (Vec<u8>, Vec<u8>) {
    let name = ServerName::try_from(HOSTNAME).expect("server name");
    let mut client = ClientConnection::new(arti_config(), name).expect("client");
    let mut server = ServerConnection::new(retry_server()).expect("server");
    let first = drain_client(&mut client);
    let mut rd = &first[..];
    while !rd.is_empty() {
        server.read_tls(&mut rd).expect("server reads");
    }
    server
        .process_new_packets()
        .expect("the server asks for a retry");
    let mut retry = Vec::new();
    while server.wants_write() {
        server.write_tls(&mut retry).expect("write to a Vec");
    }
    let mut rd = &retry[..];
    while !rd.is_empty() {
        client.read_tls(&mut rd).expect("client reads");
    }
    client.process_new_packets().expect("the client retries");
    let second = split_retry(&drain_client(&mut client));
    (first, second)
}

struct Field {
    name: &'static str,
    at: usize,
    len: usize,
}

fn u16_at(b: &[u8], at: usize) -> usize {
    usize::from(u16::from_be_bytes([b[at], b[at + 1]]))
}

fn fields(record: &[u8]) -> Vec<Field> {
    let body = 5 + 4;
    let random = body + 2;
    let session = random + 32 + 1;
    let suites = session + 32;
    let compression = suites + 2 + u16_at(record, suites);
    let mut at = compression + 1 + usize::from(record[compression]) + 2;
    let mut out = vec![
        Field {
            name: "random",
            at: random,
            len: 32,
        },
        Field {
            name: "session_id",
            at: session,
            len: 32,
        },
    ];
    while at < record.len() {
        let t = u16_at(record, at);
        let len = u16_at(record, at + 2);
        if t == 51 {
            let mut e = at + 6;
            while e < at + 4 + len {
                let n = u16_at(record, e + 2);
                out.push(Field {
                    name: "key_share",
                    at: e + 4,
                    len: n,
                });
                e += 4 + n;
            }
        }
        at += 4 + len;
    }
    assert_eq!(at, record.len(), "the extensions end with the record");
    out
}

fn blank(record: &[u8], fields: &[Field]) -> Vec<u8> {
    let mut out = record.to_vec();
    for f in fields {
        out[f.at..f.at + f.len].fill(0);
    }
    out
}

fn extensions_at(record: &[u8]) -> usize {
    let suites = 5 + 4 + 2 + 32 + 1 + 32;
    let compression = suites + 2 + u16_at(record, suites);
    compression + 1 + usize::from(record[compression]) + 2
}

fn extensions(record: &[u8]) -> Vec<(u16, Vec<u8>)> {
    let mut at = extensions_at(record);
    let mut out = Vec::new();
    while at < record.len() {
        let len = u16_at(record, at + 2);
        out.push((u16_at(record, at) as u16, record[at..at + 4 + len].to_vec()));
        at += 4 + len;
    }
    out
}

fn low_quality_integer_hash(mut x: u32) -> u32 {
    x = x.wrapping_add(0x7ed5_5d16).wrapping_add(x << 12);
    x = (x ^ 0xc761_c23c) ^ (x >> 19);
    x = x.wrapping_add(0x1656_67b1).wrapping_add(x << 5);
    x = x.wrapping_add(0xd3a2_646c) ^ (x << 9);
    x = x.wrapping_add(0xfd70_46c5).wrapping_add(x << 3);
    (x ^ 0xb55a_4f09) ^ (x >> 16)
}

fn order_of(seed: u16, types: &[u16]) -> Vec<u16> {
    let mut order = types.to_vec();
    order.sort_by_key(|t| low_quality_integer_hash((u32::from(seed) << 16) | u32::from(*t)));
    order
}

fn recover_seed(record: &[u8]) -> u16 {
    let observed: Vec<u16> = extensions(record).iter().map(|e| e.0).collect();
    let mut sorted = observed.clone();
    sorted.sort_unstable();
    (0..=u16::MAX)
        .find(|&seed| order_of(seed, &sorted) == observed)
        .expect("rustls's order is its hash of one 16-bit seed")
}

fn canonical(record: &[u8], fields: &[Field]) -> Vec<u8> {
    let b = blank(record, fields);
    let mut exts = extensions(&b);
    exts.sort_by_key(|e| e.0);
    let mut out = b[..extensions_at(&b)].to_vec();
    for e in exts {
        out.extend(e.1);
    }
    out
}

fn describe(kind: &str, record: &[u8], fields: &[Field]) -> String {
    let mut s = format!(
        "{kind} seed={} record={}",
        recover_seed(record),
        crate::hex(&blank(record, fields))
    );
    for f in fields {
        let _ = write!(s, " {}={}+{}", f.name, f.at, f.len);
    }
    s
}

fn check_samples(kind: &str, samples: &[Vec<u8>]) {
    let f0 = fields(&samples[0]);
    let c0 = canonical(&samples[0], &f0);
    let mut orders = std::collections::BTreeSet::new();
    let mut randoms = std::collections::BTreeSet::new();
    for s in samples {
        let f = fields(s);
        assert_eq!(
            canonical(s, &f),
            c0,
            "{kind}: only the fields and the order differ"
        );
        orders.insert(recover_seed(s));
        randoms.insert(s[f[0].at..f[0].at + 32].to_vec());
    }
    assert_eq!(randoms.len(), samples.len(), "{kind}: each random differs");
    assert!(orders.len() > 1, "{kind}: the order varies");
}

pub fn write(path: &std::path::Path) {
    let firsts: Vec<Vec<u8>> = (0..SAMPLES).map(|_| capture_first()).collect();
    check_samples("hello", &firsts);
    let mut pairs = Vec::new();
    for _ in 0..SAMPLES {
        let (first, second) = capture_retry();
        assert_eq!(
            canonical(&first, &fields(&first)),
            canonical(&firsts[0], &fields(&firsts[0])),
            "the in-memory hello is the socket's"
        );
        assert_eq!(
            recover_seed(&first),
            recover_seed(&second),
            "one seed per connection"
        );
        pairs.push(second);
    }
    check_samples("retry", &pairs);
    let mut out = format!(
        "# Arti 0.49's Tor link ClientHello: tor-rtcompat's rustls ClientConfig (process default\n\
         # provider ring 0.17.14, rustls 0.23.46 with tls12, resumption disabled, its accept-any\n\
         # certificate verifier) connecting to {HOSTNAME}.\n\
         # A `hello` line is one connection's first record, read from a local TCP listener. A\n\
         # `retry` line is the ClientHello record that follows the compatibility change_cipher_spec\n\
         # after a rustls server that takes only secp256r1 answers with a HelloRetryRequest.\n\
         # Each name=at+len marks a field that was zeroed. Across the {SAMPLES} connections of each\n\
         # kind, the octets outside these fields were equal once the extensions were sorted, and\n\
         # every random differed. rustls orders the extensions by a hash of each type and a 16-bit\n\
         # seed it draws for the connection; `seed` is a seed that gives the line's order.\n\
         # The `orders` line is the SHA-256 of the extension types, in order, of the first\n\
         # hello under every seed from 0 to 65535, with rustls's random source forced to\n\
         # give that seed.\n\
         # Written by vectors/generator. To regenerate:\n\
         # cargo run --release --locked --offline --manifest-path vectors/generator/Cargo.toml -- arti-hello vectors/arti/link-hello.txt\n"
    );
    let _ = writeln!(out, "hostname {}", crate::hex(HOSTNAME.as_bytes()));
    for s in &firsts {
        let _ = writeln!(out, "{}", describe("hello", s, &fields(s)));
    }
    for s in &pairs {
        let _ = writeln!(out, "{}", describe("retry", s, &fields(s)));
    }
    let _ = writeln!(out, "orders seeds=65536 sha256={}", every_seed(&firsts[0]));
    std::fs::create_dir_all(path.parent().expect("a directory")).expect("output directory");
    std::fs::write(path, out).expect("write the hello");
    println!("{}", path.display());
}
