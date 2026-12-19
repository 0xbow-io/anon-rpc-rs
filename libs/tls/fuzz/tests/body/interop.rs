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
    assert_ne!(random, session_id, "the ClientHello's random octets are drawn");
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
