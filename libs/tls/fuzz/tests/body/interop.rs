use rustls::{HandshakeKind, ServerConnection};
use tls_client::cache::{FixedGroupCache, GroupCache};
use tls_client::verify::{ServerVerifier, WebPkiVerifier};
use tls_client::{AlertDescription, CipherSuite, Client, Config, Error, NamedGroup, ServerName};
use tls_testkit::{
    Chain, KeyKind, MtcChain, NOW, SERVER_NAME, exchange, handshake, server_config,
    server_config_with,
};
use x509_verify::cert::Certificate;
use x509_verify::mtc::{MtcCa, TrustedSubtree};
use x509_verify::path::TrustAnchor;

const ALL_SUITES: [CipherSuite; 3] = CipherSuite::ALL;

struct Run {
    kind: HandshakeKind,
    group: NamedGroup,
    suite: CipherSuite,
}

fn connect(
    chain: &Chain,
    client_groups: &[NamedGroup],
    shares: &[NamedGroup],
    server_groups: &[NamedGroup],
    suites: &[CipherSuite],
    cached: Option<NamedGroup>,
    payload: &[u8],
) -> Run {
    let root = Certificate::decode(&chain.root).expect("the root decodes");
    let anchors = [TrustAnchor::from_certificate(&root).expect("the root is an anchor")];
    let verifier = WebPkiVerifier { anchors: &anchors };
    let config = Config {
        cipher_suites: suites,
        groups: client_groups,
        key_shares: shares,
        alpn: &[b"h2", b"http/1.1"],
        verifier: &verifier,
        time: NOW,
    };
    let server = server_config(chain, server_groups, suites, &[b"http/1.1"]);
    let mut server = ServerConnection::new(server).expect("server");
    let provider = PROVIDER;
    let mut client = Client::new(
        &provider,
        config,
        ServerName::Dns(SERVER_NAME.as_bytes()),
        cached,
    )
    .expect("client starts");
    check_hello_randoms(client.output());
    handshake(&mut client, &mut server).expect("handshake completes");
    assert_eq!(client.alpn_protocol(), Some(&b"http/1.1"[..]));
    echo(&mut client, &mut server, payload);
    Run {
        kind: server.handshake_kind().expect("handshake done"),
        group: client.negotiated_group().expect("connected"),
        suite: client.cipher_suite().expect("connected"),
    }
}

fn check_hello_randoms(record: &[u8]) {
    const RANDOM_AT: usize = 5 + 4 + 2;
    let random = &record[RANDOM_AT..RANDOM_AT + 32];
    assert_eq!(record[RANDOM_AT + 32], 32, "a 32-octet legacy_session_id");
    let session_id = &record[RANDOM_AT + 33..RANDOM_AT + 65];
    assert_ne!(
        random, session_id,
        "the ClientHello's random octets are drawn"
    );
}

fn echo<V: ServerVerifier>(
    client: &mut Client<'_, Prov, V>,
    server: &mut ServerConnection,
    payload: &[u8],
) {
    use std::io::{Read, Write};
    let mut sent = 0;
    let mut received = Vec::new();
    let mut at_server = Vec::new();
    let max_passes = 4 * (payload.len() / 16_384 + 2);
    let mut passes = 0;
    while received.len() < payload.len() {
        passes += 1;
        assert!(passes <= max_passes, "the echo makes progress");
        if sent < payload.len() {
            sent += client.write(&payload[sent..]).expect("write");
        }
        exchange(client, server, &mut received).expect("records flow");
        let mut buf = vec![0u8; 65_536];
        while let Ok(n) = server.reader().read(&mut buf) {
            if n == 0 {
                break;
            }
            at_server.extend_from_slice(&buf[..n]);
            server.writer().write_all(&buf[..n]).expect("server echoes");
        }
        exchange(client, server, &mut received).expect("records flow");
    }
    assert_eq!(at_server, payload, "the server received the client's data");
    assert_eq!(received, payload, "the client received the echo");
}

#[test]
fn every_group_with_and_without_retry() {
    let chain = Chain::generate(KeyKind::EcdsaP256, KeyKind::EcdsaP256, SERVER_NAME);
    let mut client_groups = NamedGroup::DEFAULT.to_vec();
    client_groups.extend([NamedGroup::Secp256r1, NamedGroup::SecP256r1MlKem768]);
    let shares = &client_groups[..1];
    for g in NamedGroup::ALL {
        let run = connect(
            &chain,
            &client_groups,
            shares,
            &[g],
            &ALL_SUITES,
            None,
            b"ping",
        );
        assert_eq!(run.group, g);
        let expected = if g == NamedGroup::SecP384r1MlKem1024 {
            HandshakeKind::Full
        } else {
            HandshakeKind::FullWithHelloRetryRequest
        };
        assert_eq!(run.kind, expected, "{g:?}");
        let cached = connect(
            &chain,
            &client_groups,
            shares,
            &[g],
            &ALL_SUITES,
            Some(g),
            b"ping",
        );
        assert_eq!(cached.kind, HandshakeKind::Full, "{g:?} from the cache");
        println!("group {g:?}: retry and cached handshakes ok");
    }
}

#[test]
fn default_shares_need_no_retry() {
    let chain = Chain::generate(KeyKind::EcdsaP256, KeyKind::EcdsaP256, SERVER_NAME);
    let servers: [&[NamedGroup]; 4] = [
        &[NamedGroup::SecP384r1MlKem1024],
        &[NamedGroup::X25519MlKem768, NamedGroup::X25519],
        &[NamedGroup::X25519MlKem768],
        &[NamedGroup::X25519],
    ];
    for server_groups in servers {
        let run = connect(
            &chain,
            &NamedGroup::DEFAULT,
            &NamedGroup::DEFAULT_SHARES,
            server_groups,
            &ALL_SUITES,
            None,
            b"ping",
        );
        assert_eq!(run.group, server_groups[0]);
        assert_eq!(run.kind, HandshakeKind::Full, "{server_groups:?}");
        println!("server {server_groups:?}: no retry");
    }
}

#[test]
fn every_suite_on_every_default_group() {
    let chain = Chain::generate(KeyKind::Ed25519, KeyKind::Ed25519, SERVER_NAME);
    for s in ALL_SUITES {
        for g in NamedGroup::DEFAULT {
            let run = connect(
                &chain,
                &NamedGroup::DEFAULT,
                &NamedGroup::DEFAULT_SHARES,
                &[g],
                &[s],
                None,
                &vec![0x5a; 40_000],
            );
            assert_eq!((run.group, run.suite), (g, s));
        }
        println!("suite {s:?}: ok on the four default groups");
    }
}

#[test]
fn every_certificate_key_kind() {
    for kind in KeyKind::ALL {
        let chain = Chain::generate(kind, kind, SERVER_NAME);
        let run = connect(
            &chain,
            &NamedGroup::DEFAULT,
            &NamedGroup::DEFAULT_SHARES,
            &NamedGroup::DEFAULT,
            &CipherSuite::DEFAULT,
            None,
            b"ping",
        );
        assert_eq!(run.group, NamedGroup::SecP384r1MlKem1024);
        println!("certificate {kind:?}: ok");
    }
}

#[test]
fn key_updates_both_ways() {
    let chain = Chain::generate(KeyKind::Ed25519, KeyKind::Ed25519, SERVER_NAME);
    let root = Certificate::decode(&chain.root).expect("the root decodes");
    let anchors = [TrustAnchor::from_certificate(&root).expect("anchor")];
    let verifier = WebPkiVerifier { anchors: &anchors };
    let config = Config {
        cipher_suites: &ALL_SUITES,
        groups: &NamedGroup::DEFAULT,
        key_shares: &NamedGroup::DEFAULT_SHARES,
        alpn: &[],
        verifier: &verifier,
        time: NOW,
    };
    let server = server_config(&chain, &NamedGroup::DEFAULT, &ALL_SUITES, &[]);
    let mut server = ServerConnection::new(server).expect("server");
    let provider = PROVIDER;
    let mut client = Client::new(
        &provider,
        config,
        ServerName::Dns(SERVER_NAME.as_bytes()),
        None,
    )
    .expect("client");
    handshake(&mut client, &mut server).expect("handshake");
    for round in 0..4u8 {
        server
            .refresh_traffic_keys()
            .expect("the server updates its keys");
        echo(&mut client, &mut server, &vec![round; 20_000]);
    }
    client.close();
    let mut received = Vec::new();
    exchange(&mut client, &mut server, &mut received).expect("close_notify flows");
}

#[test]
fn cache_saves_the_retry() {
    let chain = Chain::generate(KeyKind::Ed25519, KeyKind::Ed25519, SERVER_NAME);
    let mut cache = FixedGroupCache::<4>::default();
    let name = SERVER_NAME.as_bytes();
    let server_groups = [NamedGroup::Secp384r1];
    let first = connect(
        &chain,
        &NamedGroup::DEFAULT,
        &NamedGroup::DEFAULT_SHARES,
        &server_groups,
        &ALL_SUITES,
        cache.get(name),
        b"a",
    );
    assert_eq!(first.kind, HandshakeKind::FullWithHelloRetryRequest);
    cache.put(name, first.group);
    let second = connect(
        &chain,
        &NamedGroup::DEFAULT,
        &NamedGroup::DEFAULT_SHARES,
        &server_groups,
        &ALL_SUITES,
        cache.get(name),
        b"b",
    );
    assert_eq!(second.kind, HandshakeKind::Full);
}

fn refusal(chain: &Chain, anchor: &[u8], name: &str) -> Error {
    let root = Certificate::decode(anchor).expect("the root decodes");
    let anchors = [TrustAnchor::from_certificate(&root).expect("anchor")];
    let verifier = WebPkiVerifier { anchors: &anchors };
    let config = Config {
        cipher_suites: &ALL_SUITES,
        groups: &NamedGroup::DEFAULT,
        key_shares: &NamedGroup::DEFAULT_SHARES,
        alpn: &[],
        verifier: &verifier,
        time: NOW,
    };
    let server = server_config(chain, &NamedGroup::DEFAULT, &ALL_SUITES, &[]);
    let mut server = ServerConnection::new(server).expect("server");
    let provider = PROVIDER;
    let mut client =
        Client::new(&provider, config, ServerName::Dns(name.as_bytes()), None).expect("client");
    match handshake(&mut client, &mut server) {
        Err(tls_testkit::PumpError::Client(e)) => e,
        other => panic!("the handshake was not refused by the client: {other:?}"),
    }
}

#[test]
fn untrusted_root_and_wrong_name_are_refused() {
    let chain = Chain::generate(KeyKind::EcdsaP384, KeyKind::EcdsaP384, SERVER_NAME);
    let other = Chain::generate(KeyKind::EcdsaP384, KeyKind::EcdsaP384, SERVER_NAME);
    let e = refusal(&chain, &other.root, SERVER_NAME);
    assert_eq!(e.alert(), Some(AlertDescription::UnknownCa), "{e}");
    let e = refusal(&chain, &chain.root, "other.tls-testkit.example");
    assert_eq!(e.alert(), Some(AlertDescription::BadCertificate), "{e}");
}

fn merkle_tree_handshake(mtc: &MtcChain, trusted: bool) -> Result<(), tls_testkit::PumpError> {
    let ca_cert = Certificate::decode(&mtc.ca).expect("the CA certificate decodes");
    let mut ca = MtcCa::from_certificate(&ca_cert).expect("a Merkle Tree CA");
    let mut hash = mtc.subtree_hash;
    if !trusted {
        hash[0] ^= 1;
    }
    let subtrees = [TrustedSubtree {
        log_number: 1,
        start: 0,
        end: 1,
        hash,
    }];
    ca.trusted_subtrees = &subtrees;
    let anchors = [TrustAnchor::from_mtc_ca(&ca)];
    let verifier = WebPkiVerifier { anchors: &anchors };
    let config = Config {
        cipher_suites: &CipherSuite::DEFAULT,
        groups: &NamedGroup::DEFAULT,
        key_shares: &NamedGroup::DEFAULT_SHARES,
        alpn: &[],
        verifier: &verifier,
        time: NOW,
    };
    let server = server_config_with(
        std::slice::from_ref(&mtc.leaf),
        &mtc.leaf_key,
        &NamedGroup::DEFAULT,
        &CipherSuite::DEFAULT,
        &[],
    );
    let mut server = ServerConnection::new(server).expect("server");
    let name = ServerName::Dns(SERVER_NAME.as_bytes());
    let mut client = Client::new(&PROVIDER, config, name, None).expect("client");
    handshake(&mut client, &mut server)
}

#[test]
fn merkle_tree_certificate() {
    for kind in [KeyKind::EcdsaP256, KeyKind::MlDsa44] {
        let mtc = MtcChain::generate(kind, SERVER_NAME);
        merkle_tree_handshake(&mtc, true).expect("the client accepts the logged certificate");
        match merkle_tree_handshake(&mtc, false) {
            Err(tls_testkit::PumpError::Client(e)) => {
                assert_eq!(e.alert(), Some(AlertDescription::BadCertificate), "{e}");
            }
            other => panic!("an untrusted subtree was not refused: {other:?}"),
        }
        println!("merkle tree certificate {kind:?}: ok");
    }
}

const DUAL_GROUPS: [NamedGroup; 4] = [
    NamedGroup::X25519MlKem768,
    NamedGroup::X25519,
    NamedGroup::Secp256r1,
    NamedGroup::Secp384r1,
];
const DUAL_SHARES: [NamedGroup; 2] = [NamedGroup::X25519MlKem768, NamedGroup::X25519];
const TLS12: u16 = 0x0303;
const TLS13: u16 = 0x0304;

fn dual_server(
    chain: &Chain,
    groups: &[NamedGroup],
    suites: &[rustls::SupportedCipherSuite],
    versions: &[&'static rustls::SupportedProtocolVersion],
) -> std::sync::Arc<rustls::ServerConfig> {
    use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
    let mut p = rustls::crypto::aws_lc_rs::default_provider();
    p.kx_groups = groups
        .iter()
        .map(|g| tls_testkit::rustls_group(*g))
        .collect();
    p.cipher_suites = suites.to_vec();
    let certs = vec![
        CertificateDer::from(chain.leaf.clone()),
        CertificateDer::from(chain.intermediate.clone()),
    ];
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(chain.leaf_key.pkcs8.clone()));
    let mut c = rustls::ServerConfig::builder_with_provider(std::sync::Arc::new(p))
        .with_protocol_versions(versions)
        .expect("versions with these suites")
        .with_no_client_auth()
        .with_single_cert(certs, key)
        .expect("the generated key matches its certificate");
    c.alpn_protocols = vec![b"http/1.1".to_vec()];
    c.send_tls13_tickets = 0;
    std::sync::Arc::new(c)
}

struct Dual {
    version: u16,
    suite: u16,
    group: NamedGroup,
    kind: HandshakeKind,
}

fn connect_dual(
    anchor: &[u8],
    name: &str,
    server: std::sync::Arc<rustls::ServerConfig>,
) -> Result<Dual, tls_testkit::PumpError> {
    let root = Certificate::decode(anchor).expect("the root decodes");
    let anchors = [TrustAnchor::from_certificate(&root).expect("the root is an anchor")];
    let verifier = WebPkiVerifier { anchors: &anchors };
    let config = Config {
        cipher_suites: &ALL_SUITES,
        groups: &DUAL_GROUPS,
        key_shares: &DUAL_SHARES,
        alpn: &[b"h2", b"http/1.1"],
        verifier: &verifier,
        time: NOW,
    };
    let mut server = ServerConnection::new(server).expect("server");
    let mut client = Client::with_tls12(&PROVIDER, config, ServerName::Dns(name.as_bytes()), None)
        .expect("client starts");
    handshake(&mut client, &mut server)?;
    assert_eq!(client.alpn_protocol(), Some(&b"http/1.1"[..]));
    echo(&mut client, &mut server, &vec![0xa5; 40_000]);
    Ok(Dual {
        version: client.version().expect("connected"),
        suite: client.suite_code().expect("connected"),
        group: client.negotiated_group().expect("connected"),
        kind: server.handshake_kind().expect("handshake done"),
    })
}

fn suites_12(kind: KeyKind) -> [rustls::SupportedCipherSuite; 3] {
    use rustls::crypto::aws_lc_rs::cipher_suite as c;
    if kind == KeyKind::Rsa2048 {
        [
            c::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
            c::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
            c::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
        ]
    } else {
        [
            c::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
            c::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
            c::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
        ]
    }
}

#[test]
fn tls12_every_suite_group_and_key() {
    let kinds = [
        KeyKind::EcdsaP256,
        KeyKind::EcdsaP384,
        KeyKind::Ed25519,
        KeyKind::Rsa2048,
    ];
    for kind in kinds {
        let chain = Chain::generate(kind, kind, SERVER_NAME);
        for suite in suites_12(kind) {
            for group in [NamedGroup::X25519, NamedGroup::Secp256r1, NamedGroup::Secp384r1] {
                let server = dual_server(&chain, &[group], &[suite], &[&rustls::version::TLS12]);
                let run = connect_dual(&chain.root, SERVER_NAME, server)
                    .expect("the TLS 1.2 handshake completes");
                assert_eq!(run.version, TLS12);
                assert_eq!(run.suite, u16::from(suite.suite()));
                assert_eq!(run.group, group);
            }
        }
        println!("TLS 1.2 with a {kind:?} certificate: ok on every suite and group");
    }
}

#[test]
fn tls12_offer_takes_tls13_when_the_server_has_it() {
    use rustls::crypto::aws_lc_rs::cipher_suite as c;
    let chain = Chain::generate(KeyKind::EcdsaP256, KeyKind::EcdsaP256, SERVER_NAME);
    let both: [&'static rustls::SupportedProtocolVersion; 2] =
        [&rustls::version::TLS13, &rustls::version::TLS12];
    let suites = [
        c::TLS13_AES_128_GCM_SHA256,
        c::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
    ];
    let cases = [
        (NamedGroup::X25519MlKem768, HandshakeKind::Full),
        (
            NamedGroup::Secp256r1,
            HandshakeKind::FullWithHelloRetryRequest,
        ),
    ];
    for (group, kind) in cases {
        let server = dual_server(&chain, &[group], &suites, &both);
        let run = connect_dual(&chain.root, SERVER_NAME, server)
            .expect("the TLS 1.3 handshake completes");
        assert_eq!((run.version, run.group, run.kind), (TLS13, group, kind));
        assert_eq!(run.suite, 0x1301);
    }
}

fn refused_dual(server: std::sync::Arc<rustls::ServerConfig>, anchor: &[u8], name: &str) -> Error {
    match connect_dual(anchor, name, server) {
        Err(tls_testkit::PumpError::Client(e)) => e,
        Err(other) => panic!("the handshake was not refused by the client: {other:?}"),
        Ok(_) => panic!("the handshake completed"),
    }
}

#[test]
fn tls12_untrusted_root_and_wrong_name_are_refused() {
    let chain = Chain::generate(KeyKind::Rsa2048, KeyKind::Rsa2048, SERVER_NAME);
    let other = Chain::generate(KeyKind::Rsa2048, KeyKind::Rsa2048, SERVER_NAME);
    let only12: [&'static rustls::SupportedProtocolVersion; 1] = [&rustls::version::TLS12];
    let suites = suites_12(KeyKind::Rsa2048);
    let server = || dual_server(&chain, &[NamedGroup::X25519], &suites, &only12);
    let e = refused_dual(server(), &other.root, SERVER_NAME);
    assert_eq!(e.alert(), Some(AlertDescription::UnknownCa), "{e}");
    let e = refused_dual(server(), &chain.root, "other.tls-testkit.example");
    assert_eq!(e.alert(), Some(AlertDescription::BadCertificate), "{e}");
}

fn offered_schemes(hello: &[u8]) -> Vec<rustls::SignatureScheme> {
    let mut acceptor = rustls::server::Acceptor::default();
    let mut wire = hello;
    acceptor.read_tls(&mut wire).expect("the hello is read");
    let accepted = acceptor
        .accept()
        .map_err(|(e, _)| e)
        .expect("the hello parses")
        .expect("the hello is whole");
    accepted.client_hello().signature_schemes().to_vec()
}

fn ml_dsa_last(schemes: &[rustls::SignatureScheme]) -> bool {
    use rustls::SignatureScheme as S;
    let ml_dsa = |s: &S| matches!(s, S::ML_DSA_44 | S::ML_DSA_65 | S::ML_DSA_87);
    let first = schemes.iter().position(ml_dsa).unwrap_or(schemes.len());
    schemes.get(first..).unwrap_or_default().iter().all(ml_dsa) && first < schemes.len()
}

#[test]
fn hello_offers_ml_dsa_after_the_classical_schemes() {
    let rustls_schemes = rustls::crypto::aws_lc_rs::default_provider()
        .signature_verification_algorithms
        .supported_schemes();
    assert!(ml_dsa_last(&rustls_schemes), "{rustls_schemes:?}");
    let chain = Chain::generate(KeyKind::EcdsaP256, KeyKind::EcdsaP256, SERVER_NAME);
    let root = Certificate::decode(&chain.root).expect("the root decodes");
    let anchors = [TrustAnchor::from_certificate(&root).expect("the root is an anchor")];
    let verifier = WebPkiVerifier { anchors: &anchors };
    let config = Config {
        cipher_suites: &ALL_SUITES,
        groups: &DUAL_GROUPS,
        key_shares: &DUAL_SHARES,
        alpn: &[b"http/1.1"],
        verifier: &verifier,
        time: NOW,
    };
    let name = ServerName::Dns(SERVER_NAME.as_bytes());
    let new = Client::new(&PROVIDER, config.clone(), name, None).expect("client starts");
    let dual = Client::with_tls12(&PROVIDER, config, name, None).expect("client starts");
    for hello in [new.output(), dual.output()] {
        let ours = offered_schemes(hello);
        assert!(ml_dsa_last(&ours), "{ours:?}");
        assert!(ours.iter().all(|s| rustls_schemes.contains(s)), "{ours:?}");
    }
}
