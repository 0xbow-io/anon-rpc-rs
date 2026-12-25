mod components;
mod counting;

use std::hint::black_box;
use std::io::{Read, Write};
use std::sync::Arc;
use std::time::Instant;

use rustls::client::Resumption;
use rustls::pki_types::{CertificateDer, ServerName as RustlsName};
use rustls::{ClientConfig, ClientConnection, RootCertStore, ServerConfig, ServerConnection};
use tls_client::prf::PrfProvider;
use tls_client::verify::WebPkiVerifier;
use tls_client::{CipherSuite, Client, Config, NamedGroup, ServerName};
use tls_client_aws_lc::AwsLc;
use tls_testkit::{Chain, KeyKind, NOW, SERVER_NAME};
use x509_verify::cert::Certificate;
use x509_verify::path::TrustAnchor;

const USAGE: &str = "usage: ops <ours|floor|rustls|rustls-ring> <handshake-<group>|send-<suite>|recv-<suite>> <iterations>\n       ops <ours|floor> <schedule-<sha256|sha384>|seal-<suite>|open-<suite>|codec-hello|codec-flight> <iterations>\n  group: secp384r1mlkem1024 x25519mlkem768 secp384r1 secp256r1 x25519 rsa2048 (x25519 with an RSA chain)\n  suite: aes128gcm chacha20poly1305";
const RECORD: usize = 16_384;
const MAX_PASSES: usize = 64;

fn group(name: &str) -> Option<NamedGroup> {
    match name {
        "secp384r1mlkem1024" => Some(NamedGroup::SecP384r1MlKem1024),
        "x25519mlkem768" => Some(NamedGroup::X25519MlKem768),
        "secp384r1" => Some(NamedGroup::Secp384r1),
        "secp256r1" => Some(NamedGroup::Secp256r1),
        "x25519" => Some(NamedGroup::X25519),
        _ => None,
    }
}

fn suite(name: &str) -> Option<CipherSuite> {
    match name {
        "aes128gcm" => Some(CipherSuite::Aes128GcmSha256),
        "chacha20poly1305" => Some(CipherSuite::ChaCha20Poly1305Sha256),
        _ => None,
    }
}

struct Setup {
    chain: Chain,
    server: Arc<ServerConfig>,
    group: NamedGroup,
    suite: CipherSuite,
}

impl Setup {
    fn new(group: NamedGroup, suite: CipherSuite, key: KeyKind) -> Self {
        let chain = Chain::generate(key, key, SERVER_NAME);
        let server = tls_testkit::server_config(&chain, &NamedGroup::ALL, &CipherSuite::ALL, &[]);
        Self {
            chain,
            server,
            group,
            suite,
        }
    }

    fn rustls_client(&self, ring: bool) -> Arc<ClientConfig> {
        let mut roots = RootCertStore::empty();
        roots
            .add(CertificateDer::from(self.chain.root.clone()))
            .expect("the root is an anchor");
        let provider = if ring {
            ring_provider(self.group, self.suite)
        } else {
            tls_testkit::rustls_provider(&[self.group], &[self.suite])
        };
        let mut c = ClientConfig::builder_with_provider(Arc::new(provider))
            .with_protocol_versions(&[&rustls::version::TLS13])
            .expect("TLS 1.3")
            .with_root_certificates(roots)
            .with_no_client_auth();
        c.resumption = Resumption::disabled();
        Arc::new(c)
    }
}

fn ring_provider(group: NamedGroup, suite: CipherSuite) -> rustls::crypto::CryptoProvider {
    use rustls::crypto::ring::{cipher_suite, default_provider, kx_group};
    let mut p = default_provider();
    p.kx_groups = vec![match group {
        NamedGroup::X25519 => kx_group::X25519,
        NamedGroup::Secp256r1 => kx_group::SECP256R1,
        NamedGroup::Secp384r1 => kx_group::SECP384R1,
        _ => panic!("ring offers X25519, P-256 and P-384 only"),
    }];
    p.cipher_suites = vec![match suite {
        CipherSuite::Aes128GcmSha256 => cipher_suite::TLS13_AES_128_GCM_SHA256,
        _ => cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
    }];
    p
}

fn pump(client: &mut ClientConnection, server: &mut ServerConnection) {
    let mut buf = Vec::new();
    for _ in 0..MAX_PASSES {
        buf.clear();
        while client.wants_write() {
            client.write_tls(&mut buf).expect("writes to a vector");
        }
        let mut rest = &buf[..];
        while !rest.is_empty() {
            server.read_tls(&mut rest).expect("reads");
            server.process_new_packets().expect("the server accepts");
        }
        let sent = !buf.is_empty();
        buf.clear();
        while server.wants_write() {
            server.write_tls(&mut buf).expect("writes to a vector");
        }
        let mut rest = &buf[..];
        while !rest.is_empty() {
            client.read_tls(&mut rest).expect("reads");
            client.process_new_packets().expect("the client accepts");
        }
        if !sent && buf.is_empty() && !client.is_handshaking() {
            return;
        }
    }
    panic!("the handshake didn't finish in {MAX_PASSES} passes");
}

fn ours<P: PrfProvider>(provider: &P, setup: &Setup, op: &str, iterations: u64) {
    let root = Certificate::decode(&setup.chain.root).expect("the root decodes");
    let anchors = [TrustAnchor::from_certificate(&root).expect("the root is an anchor")];
    let verifier = WebPkiVerifier { anchors: &anchors };
    let groups = [setup.group];
    let suites = [setup.suite];
    let config = Config {
        cipher_suites: &suites,
        groups: &groups,
        key_shares: &groups,
        alpn: &[],
        verifier: &verifier,
        time: NOW,
    };
    let connect = || {
        let mut server = ServerConnection::new(setup.server.clone()).expect("server");
        let name = ServerName::Dns(SERVER_NAME.as_bytes());
        let mut client = Client::new(provider, config.clone(), name, None).expect("client");
        tls_testkit::handshake(&mut client, &mut server).expect("connects");
        (client, server)
    };
    if op == "handshake" {
        for _ in 0..iterations {
            black_box(connect());
        }
        return;
    }
    let (mut client, mut server) = connect();
    let data = vec![0x5au8; RECORD];
    let mut read = vec![0u8; RECORD];
    #[expect(
        clippy::disallowed_methods,
        reason = "two records, reserved so the loop's allocations are the client's"
    )]
    let mut wire = Vec::with_capacity(2 * RECORD);
    for _ in 0..iterations {
        if op == "send" {
            let n = client.write(black_box(&data)).expect("writes");
            assert_eq!(n, RECORD);
            let len = client.output().len();
            black_box(client.output());
            client.consume_output(len);
        } else {
            server.writer().write_all(&data).expect("the server writes");
            wire.clear();
            server.write_tls(&mut wire).expect("writes to a vector");
            let mut at = 0;
            while at < wire.len() {
                at += client.input(&wire[at..]).expect("opens");
            }
            let mut got = 0;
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

fn theirs(setup: &Setup, op: &str, iterations: u64, ring: bool) {
    let config = setup.rustls_client(ring);
    let name = RustlsName::try_from(SERVER_NAME).expect("a DNS name");
    let connect = || {
        let mut server = ServerConnection::new(setup.server.clone()).expect("server");
        let mut client = ClientConnection::new(config.clone(), name.clone()).expect("client");
        pump(&mut client, &mut server);
        (client, server)
    };
    if op == "handshake" {
        for _ in 0..iterations {
            black_box(connect());
        }
        return;
    }
    let (mut client, mut server) = connect();
    let data = vec![0x5au8; RECORD];
    let mut read = vec![0u8; RECORD];
    #[expect(
        clippy::disallowed_methods,
        reason = "two records, reserved so the loop's allocations are the client's"
    )]
    let mut wire = Vec::with_capacity(2 * RECORD);
    for _ in 0..iterations {
        if op == "send" {
            client.writer().write_all(black_box(&data)).expect("writes");
            client
                .write_tls(&mut std::io::sink())
                .expect("drops the record");
        } else {
            server.writer().write_all(&data).expect("the server writes");
            wire.clear();
            server.write_tls(&mut wire).expect("writes to a vector");
            let mut rest = &wire[..];
            while !rest.is_empty() {
                client.read_tls(&mut rest).expect("reads");
                client.process_new_packets().expect("opens");
            }
            client.reader().read_exact(&mut read).expect("reads");
        }
    }
}

fn component(imp: &str, op: &str, iterations: u64) -> Option<std::process::ExitCode> {
    #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
    let start = Instant::now();
    let (known, allocations, bytes) = counting::count(|| match imp {
        "ours" => components::run(&AwsLc, op, iterations),
        _ => components::run(&tls_testkit::FLOOR, op, iterations),
    });
    if !known {
        return None;
    }
    let elapsed = start.elapsed().as_nanos();
    println!("wall_ns_per_op {}", elapsed / u128::from(iterations.max(1)));
    println!("heap_allocations {allocations}");
    println!("heap_bytes {bytes}");
    Some(std::process::ExitCode::SUCCESS)
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [imp, op, iterations] = args.as_slice() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    if let (Ok(n), "ours" | "floor") = (iterations.parse::<u64>(), imp.as_str())
        && let Some(code) = component(imp, op, n)
    {
        return code;
    }
    let parsed = op.split_once('-').and_then(|(kind, arg)| match kind {
        "handshake" if arg == "rsa2048" => Some((
            kind,
            NamedGroup::X25519,
            CipherSuite::Aes128GcmSha256,
            KeyKind::Rsa2048,
        )),
        "handshake" => Some((
            kind,
            group(arg)?,
            CipherSuite::Aes128GcmSha256,
            KeyKind::EcdsaP256,
        )),
        "send" | "recv" => Some((kind, NamedGroup::X25519, suite(arg)?, KeyKind::EcdsaP256)),
        _ => None,
    });
    let (Ok(iterations), Some((kind, g, s, key)), true) = (
        iterations.parse::<u64>(),
        parsed,
        matches!(imp.as_str(), "ours" | "floor" | "rustls" | "rustls-ring"),
    ) else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let setup = Setup::new(g, s, key);
    #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
    let start = Instant::now();
    let ((), allocations, bytes) = counting::count(|| match imp.as_str() {
        "ours" => ours(&AwsLc, &setup, kind, iterations),
        "floor" => ours(&tls_testkit::FLOOR, &setup, kind, iterations),
        "rustls-ring" => theirs(&setup, kind, iterations, true),
        _ => theirs(&setup, kind, iterations, false),
    });
    let elapsed = start.elapsed().as_nanos();
    let per_op = |total: u128| total / u128::from(iterations.max(1));
    println!("wall_ns_per_op {}", per_op(elapsed));
    println!("heap_allocations {allocations}");
    println!("heap_bytes {bytes}");
    std::process::ExitCode::SUCCESS
}
