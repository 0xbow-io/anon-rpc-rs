use std::collections::BTreeMap;
use std::sync::Arc;
#[expect(
    clippy::disallowed_types,
    reason = "rustls's KeyLog is Sync; the test reads the master secret it logs"
)]
use std::sync::Mutex;

use aws_lc_rs::{aead as lc_aead, digest as lc_digest, hmac as lc_hmac};
use rustls::crypto::aws_lc_rs::{cipher_suite as cs, kx_group as kx, sign::any_supported_type};
use rustls::crypto::{CryptoProvider, SupportedKxGroup};
use rustls::pki_types::{
    CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, SubjectPublicKeyInfoDer,
};
use rustls::sign::{CertifiedKey, Signer, SigningKey, SingleCertAndKey};
use rustls::{
    HandshakeKind, KeyLog, ServerConfig, ServerConnection, SignatureAlgorithm, SignatureScheme,
    SupportedCipherSuite, SupportedProtocolVersion,
};
use tls_client::{AlertDescription, Error, LinkClient, LinkConfig, LinkVerifier, Reason};
use tls_testkit::{Key, KeyKind, NOW};

const HOSTNAME: &str = "www.q7xk2mfa0bz3e.net";
const MAX_FLIGHTS: usize = 16;
static ONLY_12: &[&SupportedProtocolVersion] = &[&rustls::version::TLS12];
static ONLY_13: &[&SupportedProtocolVersion] = &[&rustls::version::TLS13];
static BOTH: &[&SupportedProtocolVersion] = &[&rustls::version::TLS13, &rustls::version::TLS12];

type Link<'c> = LinkClient<'c, Prov, LinkVerifier>;

#[derive(Debug)]
struct Pinned {
    inner: Arc<dyn SigningKey>,
    scheme: SignatureScheme,
    corrupt: bool,
    forced: bool,
}

#[derive(Debug)]
struct Flip {
    inner: Box<dyn Signer>,
    corrupt: bool,
}

impl SigningKey for Pinned {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn Signer>> {
        if !self.forced && !offered.contains(&self.scheme) {
            return None;
        }
        let inner = self.inner.choose_scheme(&[self.scheme])?;
        Some(Box::new(Flip {
            inner,
            corrupt: self.corrupt,
        }))
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        self.inner.public_key()
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        self.inner.algorithm()
    }
}

impl Signer for Flip {
    fn sign(&self, message: &[u8]) -> Result<Vec<u8>, rustls::Error> {
        let mut s = self.inner.sign(message)?;
        if self.corrupt {
            let last = s.len() - 1;
            s[last] ^= 1;
        }
        Ok(s)
    }

    fn scheme(&self) -> SignatureScheme {
        self.inner.scheme()
    }
}

#[derive(Debug, Default)]
#[expect(
    clippy::disallowed_types,
    reason = "rustls's KeyLog is Sync; the test reads the master secret it logs"
)]
struct MasterLog(Mutex<BTreeMap<String, Vec<u8>>>);

impl KeyLog for MasterLog {
    fn log(&self, label: &str, _client_random: &[u8], secret: &[u8]) {
        self.0
            .lock()
            .expect("key log")
            .insert(label.to_string(), secret.to_vec());
    }
}

impl MasterLog {
    fn master(&self) -> Vec<u8> {
        self.0.lock().expect("key log")["CLIENT_RANDOM"].clone()
    }
}

#[derive(Clone, Copy, Debug)]
struct Suite12 {
    code: u16,
    rustls: &'static SupportedCipherSuite,
}

const ECDSA_SUITES: [Suite12; 3] = [
    Suite12 {
        code: 0xc02c,
        rustls: &cs::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
    },
    Suite12 {
        code: 0xc02b,
        rustls: &cs::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
    },
    Suite12 {
        code: 0xcca9,
        rustls: &cs::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
    },
];
const RSA_SUITES: [Suite12; 3] = [
    Suite12 {
        code: 0xc030,
        rustls: &cs::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
    },
    Suite12 {
        code: 0xc02f,
        rustls: &cs::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
    },
    Suite12 {
        code: 0xcca8,
        rustls: &cs::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
    },
];
const SUITES_13: [(u16, &SupportedCipherSuite); 3] = [
    (0x1302, &cs::TLS13_AES_256_GCM_SHA384),
    (0x1301, &cs::TLS13_AES_128_GCM_SHA256),
    (0x1303, &cs::TLS13_CHACHA20_POLY1305_SHA256),
];
const GROUPS: [(tls_client::NamedGroup, &dyn SupportedKxGroup); 3] = [
    (tls_client::NamedGroup::X25519, kx::X25519),
    (tls_client::NamedGroup::Secp256r1, kx::SECP256R1),
    (tls_client::NamedGroup::Secp384r1, kx::SECP384R1),
];

struct Signing {
    kind: KeyKind,
    scheme: SignatureScheme,
}

const SIGNINGS: [Signing; 9] = [
    Signing {
        kind: KeyKind::EcdsaP256,
        scheme: SignatureScheme::ECDSA_NISTP256_SHA256,
    },
    Signing {
        kind: KeyKind::EcdsaP384,
        scheme: SignatureScheme::ECDSA_NISTP384_SHA384,
    },
    Signing {
        kind: KeyKind::Ed25519,
        scheme: SignatureScheme::ED25519,
    },
    Signing {
        kind: KeyKind::Rsa2048,
        scheme: SignatureScheme::RSA_PKCS1_SHA256,
    },
    Signing {
        kind: KeyKind::Rsa2048,
        scheme: SignatureScheme::RSA_PKCS1_SHA384,
    },
    Signing {
        kind: KeyKind::Rsa2048,
        scheme: SignatureScheme::RSA_PKCS1_SHA512,
    },
    Signing {
        kind: KeyKind::Rsa2048,
        scheme: SignatureScheme::RSA_PSS_SHA256,
    },
    Signing {
        kind: KeyKind::Rsa2048,
        scheme: SignatureScheme::RSA_PSS_SHA384,
    },
    Signing {
        kind: KeyKind::Rsa2048,
        scheme: SignatureScheme::RSA_PSS_SHA512,
    },
];

struct Identity {
    kind: KeyKind,
    leaf: Vec<u8>,
    key: Key,
}

fn identities() -> Vec<Identity> {
    [
        KeyKind::EcdsaP256,
        KeyKind::EcdsaP384,
        KeyKind::Ed25519,
        KeyKind::Rsa2048,
    ]
    .into_iter()
    .map(|kind| {
        let chain = tls_testkit::Chain::generate(kind, kind, HOSTNAME);
        Identity {
            kind,
            leaf: chain.leaf,
            key: chain.leaf_key,
        }
    })
    .collect()
}

struct Server {
    suites: Vec<SupportedCipherSuite>,
    groups: Vec<&'static dyn SupportedKxGroup>,
    versions: &'static [&'static SupportedProtocolVersion],
    scheme: SignatureScheme,
    corrupt: bool,
    forced: bool,
    ocsp: Option<Vec<u8>>,
}

fn server(id: &Identity, s: &Server, log: Arc<MasterLog>) -> ServerConnection {
    let mut provider = rustls::crypto::aws_lc_rs::default_provider();
    provider.cipher_suites.clone_from(&s.suites);
    provider.kx_groups.clone_from(&s.groups);
    let der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(id.key.pkcs8.clone()));
    let inner = any_supported_type(&der).expect("the key loads");
    let signing = Arc::new(Pinned {
        inner,
        scheme: s.scheme,
        corrupt: s.corrupt,
        forced: s.forced,
    });
    let mut certified = CertifiedKey::new(vec![CertificateDer::from(id.leaf.clone())], signing);
    certified.ocsp.clone_from(&s.ocsp);
    let mut c = ServerConfig::builder_with_provider(Arc::new(CryptoProvider { ..provider }))
        .with_protocol_versions(s.versions)
        .expect("versions")
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(SingleCertAndKey::from(certified)));
    c.send_tls13_tickets = 0;
    c.key_log = log;
    ServerConnection::new(Arc::new(c)).expect("server")
}

fn client(provider: &Prov) -> Link<'_> {
    let config = LinkConfig {
        verifier: LinkVerifier::new(),
        time: NOW,
    };
    LinkClient::new(provider, config, HOSTNAME.as_bytes()).expect("the client starts")
}

fn to_server(client: &mut Link<'_>, server: &mut ServerConnection) -> Result<bool, rustls::Error> {
    let mut moved = false;
    while !client.output().is_empty() {
        let n = server
            .read_tls(&mut &client.output()[..])
            .expect("the server reads");
        client.consume_output(n);
        server.process_new_packets()?;
        moved = true;
    }
    Ok(moved)
}

fn from_server(server: &mut ServerConnection) -> Vec<u8> {
    let mut buf = Vec::new();
    while server.wants_write() {
        server.write_tls(&mut buf).expect("the server writes");
    }
    buf
}

fn feed(client: &mut Link<'_>, mut data: &[u8], received: &mut Vec<u8>) -> Result<(), Error> {
    while !data.is_empty() {
        let n = client.input(data)?;
        data = &data[n..];
        let mut chunk = [0u8; 4096];
        loop {
            let r = client.read(&mut chunk)?;
            if r == 0 {
                break;
            }
            received.extend_from_slice(&chunk[..r]);
        }
    }
    Ok(())
}

#[derive(Debug)]
enum Failure {
    Client(Error),
    Server,
    Stalled,
}

fn run(
    client: &mut Link<'_>,
    server: &mut ServerConnection,
    tamper: &mut dyn FnMut(usize, &mut Vec<u8>),
) -> Result<(), Failure> {
    let mut received = Vec::new();
    for flight in 0..MAX_FLIGHTS {
        let moved = to_server(client, server).map_err(|_| Failure::Server)?;
        let mut buf = from_server(server);
        tamper(flight, &mut buf);
        let fed = !buf.is_empty();
        feed(client, &buf, &mut received).map_err(Failure::Client)?;
        if client.is_connected() && !server.is_handshaking() && client.output().is_empty() {
            return Ok(());
        }
        if !moved && !fed {
            return Err(Failure::Stalled);
        }
    }
    Err(Failure::Stalled)
}

fn echo(client: &mut Link<'_>, server: &mut ServerConnection, payload: &[u8]) {
    use std::io::{Read, Write};
    let mut sent = 0;
    let mut received = Vec::new();
    let mut passes = 0;
    while received.len() < payload.len() {
        passes += 1;
        assert!(
            passes <= 4 * (payload.len() / 16_384 + 2),
            "the echo makes progress"
        );
        if sent < payload.len() {
            sent += client.write(&payload[sent..]).expect("write");
        }
        to_server(client, server).expect("the server takes the data");
        let mut buf = vec![0u8; 65_536];
        while let Ok(n) = server.reader().read(&mut buf) {
            if n == 0 {
                break;
            }
            server
                .writer()
                .write_all(&buf[..n])
                .expect("the server echoes");
        }
        let records = from_server(server);
        feed(client, &records, &mut received).expect("the client reads the echo");
    }
    assert_eq!(received, payload, "the echo returns the payload");
}

fn sha256(b: &[u8]) -> [u8; 32] {
    lc_digest::digest(&lc_digest::SHA256, b)
        .as_ref()
        .try_into()
        .expect("32 octets")
}

fn connect(
    id: &Identity,
    s: &Server,
    payload: &[u8],
) -> (u16, u16, tls_client::NamedGroup, HandshakeKind) {
    let provider = PROVIDER;
    let mut c = client(&provider);
    let mut srv = server(id, s, Arc::new(MasterLog::default()));
    run(&mut c, &mut srv, &mut |_, _| {}).expect("the handshake completes");
    echo(&mut c, &mut srv, payload);
    assert_eq!(c.verifier().leaf_sha256(), Some(sha256(&id.leaf)));
    (
        c.version().expect("connected"),
        c.cipher_suite().expect("connected"),
        c.negotiated_group().expect("connected"),
        srv.handshake_kind().expect("handshake done"),
    )
}

fn compatible(id: &Identity, sig: &Signing) -> bool {
    id.kind == sig.kind
}

#[test]
fn tls12_every_suite_group_and_signature() {
    let ids = identities();
    let mut count = 0;
    for sig in &SIGNINGS {
        let id = ids
            .iter()
            .find(|i| compatible(i, sig))
            .expect("an identity");
        let suites = if id.kind == KeyKind::Rsa2048 {
            RSA_SUITES
        } else {
            ECDSA_SUITES
        };
        for suite in suites {
            for (group, rustls_group) in GROUPS {
                let s = Server {
                    suites: vec![*suite.rustls],
                    groups: vec![rustls_group],
                    versions: ONLY_12,
                    scheme: sig.scheme,
                    corrupt: false,
                    forced: false,
                    ocsp: None,
                };
                let got = connect(id, &s, &vec![0x5a; 20_000]);
                let expected = (0x0303, suite.code, group, HandshakeKind::Full);
                assert_eq!(got, expected, "{:?} {:04x}", sig.scheme, suite.code);
                count += 1;
            }
        }
    }
    assert_eq!(count, 81);
    println!("TLS 1.2: {count} handshakes, every suite, group and signature scheme");
}

#[test]
fn tls13_every_suite_group_and_signature_with_retry() {
    let ids = identities();
    let mut count = 0;
    for sig in SIGNINGS
        .iter()
        .filter(|s| !format!("{:?}", s.scheme).contains("PKCS1"))
    {
        let id = ids
            .iter()
            .find(|i| compatible(i, sig))
            .expect("an identity");
        for (code, suite) in SUITES_13 {
            for (group, rustls_group) in GROUPS {
                let s = Server {
                    suites: vec![*suite],
                    groups: vec![rustls_group],
                    versions: BOTH,
                    scheme: sig.scheme,
                    corrupt: false,
                    forced: false,
                    ocsp: None,
                };
                let got = connect(id, &s, &vec![0xa5; 20_000]);
                let kind = if group == tls_client::NamedGroup::X25519 {
                    HandshakeKind::Full
                } else {
                    HandshakeKind::FullWithHelloRetryRequest
                };
                assert_eq!(
                    got,
                    (0x0304, code, group, kind),
                    "{:?} {code:04x}",
                    sig.scheme
                );
                count += 1;
            }
        }
    }
    assert_eq!(count, 54);
    println!("TLS 1.3: {count} handshakes, retries for secp256r1 and secp384r1");
}

#[test]
fn tls12_certificate_status() {
    let ids = identities();
    let s = Server {
        suites: vec![*ECDSA_SUITES[1].rustls],
        groups: vec![kx::X25519],
        versions: ONLY_12,
        scheme: SignatureScheme::ECDSA_NISTP256_SHA256,
        corrupt: false,
        forced: false,
        ocsp: Some(b"an OCSP response".to_vec()),
    };
    let got = connect(&ids[0], &s, b"ping");
    assert_eq!(got.0, 0x0303);
}

#[test]
fn tls13_certificate_status() {
    let ids = identities();
    let s = Server {
        suites: vec![cs::TLS13_AES_128_GCM_SHA256],
        groups: vec![kx::X25519],
        versions: ONLY_13,
        scheme: SignatureScheme::ECDSA_NISTP256_SHA256,
        corrupt: false,
        forced: false,
        ocsp: Some(b"an OCSP response".to_vec()),
    };
    let got = connect(&ids[0], &s, b"ping");
    assert_eq!(got.0, 0x0304);
}

fn refusal(s: &Server, tamper: &mut dyn FnMut(usize, &mut Vec<u8>)) -> (Error, Vec<u8>) {
    let ids = identities();
    let id = ids
        .iter()
        .find(|i| i.kind == KeyKind::EcdsaP256)
        .expect("P-256");
    refusal_by(id, s, tamper)
}

fn refusal_by(
    id: &Identity,
    s: &Server,
    tamper: &mut dyn FnMut(usize, &mut Vec<u8>),
) -> (Error, Vec<u8>) {
    let provider = PROVIDER;
    let mut c = client(&provider);
    let mut srv = server(id, s, Arc::new(MasterLog::default()));
    let Err(Failure::Client(e)) = run(&mut c, &mut srv, tamper) else {
        panic!("the client refuses");
    };
    assert_eq!(c.error(), Some(e));
    (e, c.output().to_vec())
}

fn p256_tls12(corrupt: bool) -> Server {
    Server {
        suites: vec![*ECDSA_SUITES[1].rustls],
        groups: vec![kx::X25519],
        versions: ONLY_12,
        scheme: SignatureScheme::ECDSA_NISTP256_SHA256,
        corrupt,
        forced: false,
        ocsp: None,
    }
}

fn server_hello_extensions(flight: &mut [u8]) -> (usize, usize) {
    assert_eq!(flight[0], 22, "a handshake record");
    assert_eq!(flight[5], 2, "a ServerHello");
    let sid_len = usize::from(flight[5 + 4 + 2 + 32]);
    let at = 5 + 4 + 2 + 32 + 1 + sid_len + 2 + 1;
    let len = usize::from(u16::from_be_bytes([flight[at], flight[at + 1]]));
    (at, len)
}

fn adjust(flight: &mut [u8], at: usize, delta: usize) {
    let fix16 = |f: &mut [u8], i: usize| {
        let v = u16::from_be_bytes([f[i], f[i + 1]]) - u16::try_from(delta).expect("small");
        f[i..i + 2].copy_from_slice(&v.to_be_bytes());
    };
    fix16(flight, 3);
    fix16(flight, 7);
    fix16(flight, at);
}

fn remove_extension(flight: &mut Vec<u8>, t: u16) {
    let (at, len) = server_hello_extensions(flight);
    let mut i = at + 2;
    while i < at + 2 + len {
        let et = u16::from_be_bytes([flight[i], flight[i + 1]]);
        let el = usize::from(u16::from_be_bytes([flight[i + 2], flight[i + 3]]));
        if et == t {
            flight.drain(i..i + 4 + el);
            adjust(flight, at, 4 + el);
            return;
        }
        i += 4 + el;
    }
    panic!("the ServerHello carries extension {t}");
}

fn alert_sent(out: &[u8], a: AlertDescription) {
    assert_eq!(
        out,
        [21, 3, 3, 0, 2, 2, a.code()],
        "a fatal plaintext alert"
    );
}

#[test]
fn tls12_refuses_a_server_without_extended_master_secret() {
    let (e, out) = refusal(&p256_tls12(false), &mut |flight, buf| {
        if flight == 0 {
            remove_extension(buf, 23);
        }
    });
    assert_eq!(
        e,
        Error::Local(
            AlertDescription::HandshakeFailure,
            Reason::ExtendedMasterSecret
        )
    );
    alert_sent(&out, AlertDescription::HandshakeFailure);
}

#[test]
fn tls12_refuses_an_unoffered_suite() {
    for code in [0xc013u16, 0x009c, 0x1301, 0xc02f] {
        let (e, out) = refusal(&p256_tls12(false), &mut |flight, buf| {
            if flight == 0 {
                let sid_len = usize::from(buf[5 + 4 + 2 + 32]);
                let at = 5 + 4 + 2 + 32 + 1 + sid_len;
                buf[at..at + 2].copy_from_slice(&code.to_be_bytes());
            }
        });
        let expected = if code == 0xc02f {
            Error::Local(AlertDescription::IllegalParameter, Reason::SignatureScheme)
        } else {
            Error::Local(AlertDescription::IllegalParameter, Reason::CipherSuite)
        };
        assert_eq!(e, expected, "{code:04x}");
        alert_sent(&out, AlertDescription::IllegalParameter);
    }
}

#[test]
fn tls12_refuses_a_bad_server_key_exchange_signature() {
    let (e, out) = refusal(&p256_tls12(true), &mut |_, _| {});
    assert_eq!(
        e,
        Error::Local(AlertDescription::DecryptError, Reason::Signature)
    );
    alert_sent(&out, AlertDescription::DecryptError);
}

#[test]
fn tls13_refuses_a_bad_certificate_verify_signature() {
    let mut s = p256_tls12(true);
    s.versions = ONLY_13;
    s.suites = vec![cs::TLS13_AES_128_GCM_SHA256];
    let (e, _) = refusal(&s, &mut |_, _| {});
    assert_eq!(
        e,
        Error::Local(AlertDescription::DecryptError, Reason::Signature)
    );
}

#[test]
fn tls13_refuses_an_unoffered_certificate_verify_scheme() {
    let signings = [
        (KeyKind::MlDsa44, SignatureScheme::ML_DSA_44),
        (KeyKind::MlDsa65, SignatureScheme::ML_DSA_65),
        (KeyKind::MlDsa87, SignatureScheme::ML_DSA_87),
    ];
    for (kind, scheme) in signings {
        let chain = tls_testkit::Chain::generate(kind, kind, HOSTNAME);
        let id = Identity {
            kind,
            leaf: chain.leaf,
            key: chain.leaf_key,
        };
        let s = Server {
            suites: vec![cs::TLS13_AES_128_GCM_SHA256],
            groups: vec![kx::X25519],
            versions: ONLY_13,
            scheme,
            corrupt: false,
            forced: true,
            ocsp: None,
        };
        let (e, _) = refusal_by(&id, &s, &mut |_, _| {});
        assert_eq!(
            e,
            Error::Local(AlertDescription::IllegalParameter, Reason::SignatureScheme),
            "{scheme:?}"
        );
    }
}

fn prf(secret: &[u8], label: &[u8], seed: &[&[u8]], out: &mut [u8]) {
    let key = lc_hmac::Key::new(lc_hmac::HMAC_SHA256, secret);
    let mut ls = label.to_vec();
    for s in seed {
        ls.extend_from_slice(s);
    }
    let mut a = lc_hmac::sign(&key, &ls).as_ref().to_vec();
    for chunk in out.chunks_mut(32) {
        let mut input = a.clone();
        input.extend_from_slice(&ls);
        let block = lc_hmac::sign(&key, &input);
        chunk.copy_from_slice(&block.as_ref()[..chunk.len()]);
        a = lc_hmac::sign(&key, &a).as_ref().to_vec();
    }
}

struct Keys12 {
    client_key: Vec<u8>,
    server_key: Vec<u8>,
    client_salt: Vec<u8>,
    server_salt: Vec<u8>,
    explicit_base: Vec<u8>,
}

fn aes128_keys(master: &[u8], client_random: &[u8], server_random: &[u8]) -> Keys12 {
    let mut kb = [0u8; 48];
    prf(
        master,
        b"key expansion",
        &[server_random, client_random],
        &mut kb,
    );
    Keys12 {
        client_key: kb[..16].to_vec(),
        server_key: kb[16..32].to_vec(),
        client_salt: kb[32..36].to_vec(),
        server_salt: kb[36..40].to_vec(),
        explicit_base: kb[40..48].to_vec(),
    }
}

fn gcm(
    key: &[u8],
    salt: &[u8],
    explicit: &[u8],
    seq: u64,
    t: u8,
    len: usize,
) -> (lc_aead::LessSafeKey, lc_aead::Nonce, lc_aead::Aad<[u8; 13]>) {
    let k = lc_aead::LessSafeKey::new(
        lc_aead::UnboundKey::new(&lc_aead::AES_128_GCM, key).expect("key"),
    );
    let mut n = [0u8; 12];
    n[..4].copy_from_slice(salt);
    n[4..].copy_from_slice(explicit);
    let mut aad = [0u8; 13];
    aad[..8].copy_from_slice(&seq.to_be_bytes());
    aad[8] = t;
    aad[9..11].copy_from_slice(&[3, 3]);
    aad[11..].copy_from_slice(&u16::try_from(len).expect("short").to_be_bytes());
    (
        k,
        lc_aead::Nonce::assume_unique_for_key(n),
        lc_aead::Aad::from(aad),
    )
}

fn open(key: &[u8], salt: &[u8], seq: u64, record: &[u8]) -> Vec<u8> {
    let explicit = &record[5..13];
    let mut body = record[13..].to_vec();
    let (k, n, aad) = gcm(key, salt, explicit, seq, record[0], body.len() - 16);
    let plain = k
        .open_in_place(n, aad, &mut body)
        .expect("the record opens");
    plain.to_vec()
}

fn seal(key: &[u8], salt: &[u8], seq: u64, t: u8, explicit: &[u8], plain: &[u8]) -> Vec<u8> {
    let (k, n, aad) = gcm(key, salt, explicit, seq, t, plain.len());
    let mut body = plain.to_vec();
    k.seal_in_place_append_tag(n, aad, &mut body)
        .expect("seals");
    let mut rec = vec![t, 3, 3];
    rec.extend_from_slice(&u16::try_from(8 + body.len()).expect("short").to_be_bytes());
    rec.extend_from_slice(explicit);
    rec.extend_from_slice(&body);
    rec
}

fn randoms(client_hello_record: &[u8], first_flight: &[u8]) -> ([u8; 32], [u8; 32]) {
    let c: [u8; 32] = client_hello_record[11..43].try_into().expect("32");
    let s: [u8; 32] = first_flight[11..43].try_into().expect("32");
    (c, s)
}

fn records(buf: &[u8]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < buf.len() {
        let len = usize::from(u16::from_be_bytes([buf[at + 3], buf[at + 4]]));
        out.push((at, 5 + len));
        at += 5 + len;
    }
    out
}

struct Session<'c> {
    client: Link<'c>,
    server: ServerConnection,
    log: Arc<MasterLog>,
    client_random: [u8; 32],
    server_random: [u8; 32],
}

fn session<'c>(
    provider: &'c Prov,
    tamper: &mut dyn FnMut(&Keys12, usize, &mut Vec<u8>),
) -> (Session<'c>, Result<(), Failure>) {
    let ids = identities();
    let id = ids
        .iter()
        .find(|i| i.kind == KeyKind::EcdsaP256)
        .expect("P-256");
    let mut client = client(provider);
    let hello = client.output().to_vec();
    let log = Arc::new(MasterLog::default());
    let mut server = server(id, &p256_tls12(false), log.clone());
    let mut rands = None;
    let r = run(&mut client, &mut server, &mut |flight, buf| {
        if flight == 0 {
            rands = Some(randoms(&hello, buf));
        } else if let Some((c, s)) = rands {
            let keys = aes128_keys(&log.master(), &c, &s);
            tamper(&keys, flight, buf);
        }
    });
    let (client_random, server_random) = rands.expect("a ServerHello");
    (
        Session {
            client,
            server,
            log,
            client_random,
            server_random,
        },
        r,
    )
}

#[test]
fn tls12_refuses_a_bad_server_finished() {
    let provider = PROVIDER;
    let (s, r) = session(&provider, &mut |keys, flight, buf| {
        if flight != 1 {
            return;
        }
        let recs = records(buf);
        assert_eq!(recs.len(), 2, "ChangeCipherSpec and Finished");
        let (at, len) = recs[1];
        let rec = buf[at..at + len].to_vec();
        let mut plain = open(&keys.server_key, &keys.server_salt, 0, &rec);
        assert_eq!(plain[..4], [20, 0, 0, 12], "the server's Finished");
        plain[15] ^= 1;
        let resealed = seal(
            &keys.server_key,
            &keys.server_salt,
            0,
            22,
            &rec[5..13],
            &plain,
        );
        buf.splice(at..at + len, resealed);
    });
    let Err(Failure::Client(e)) = r else {
        panic!("the client refuses");
    };
    assert_eq!(
        e,
        Error::Local(AlertDescription::DecryptError, Reason::Finished)
    );
    let keys = aes128_keys(&s.log.master(), &s.client_random, &s.server_random);
    let out = s.client.output();
    assert_eq!(&out[..3], [21, 3, 3], "an alert record");
    let alert = open(&keys.client_key, &keys.client_salt, 1, out);
    assert_eq!(alert, [2, AlertDescription::DecryptError.code()]);
}

#[test]
fn tls12_answers_hello_request_with_no_renegotiation() {
    let provider = PROVIDER;
    let (mut s, r) = session(&provider, &mut |_, _, _| {});
    r.expect("the handshake completes");
    let keys = aes128_keys(&s.log.master(), &s.client_random, &s.server_random);
    let hello_request = seal(
        &keys.server_key,
        &keys.server_salt,
        1,
        22,
        &[0, 0, 0, 0, 0, 0, 0, 1],
        &[0, 0, 0, 0],
    );
    let mut received = Vec::new();
    feed(&mut s.client, &hello_request, &mut received).expect("the client stays up");
    assert!(s.client.is_connected());
    let out = s.client.output();
    let alert = open(&keys.client_key, &keys.client_salt, 1, out);
    assert_eq!(alert, [1, 100], "a warning no_renegotiation alert");
    let mut explicit = keys.explicit_base.clone();
    explicit[7] ^= 1;
    assert_eq!(
        out[5..13],
        explicit,
        "rustls's explicit nonce: the key block's extra octets XOR the sequence number"
    );
    s.client.consume_output(s.client.output().len());
    let _ = s.server.process_new_packets();
}

#[test]
fn tls12_refuses_a_malformed_authorities_list() {
    let (e, out) = refusal(&p256_tls12(false), &mut |flight, buf| {
        if flight == 0 {
            let done = [14, 0, 0, 0];
            assert_eq!(buf[buf.len() - 4..], done, "a ServerHelloDone");
            let request = [13, 0, 0, 10, 1, 64, 0, 2, 4, 3, 0, 2, 0, 5];
            let at = buf.len();
            buf.extend_from_slice(&[22, 3, 3, 0, 14]);
            buf.extend_from_slice(&request);
            let (last, len) = *records(&buf[..at]).last().expect("a record");
            let kept = u16::try_from(len - 5 - done.len()).expect("one record");
            buf.drain(at - done.len()..at);
            if kept == 0 {
                buf.drain(last..last + 5);
            } else {
                buf[last + 3..last + 5].copy_from_slice(&kept.to_be_bytes());
            }
        }
    });
    assert_eq!(
        e,
        Error::Local(AlertDescription::DecodeError, Reason::Decode)
    );
    alert_sent(&out, AlertDescription::DecodeError);
}

#[test]
fn tls12_reads_every_record_under_the_read_keys() {
    let (e, _) = refusal(&p256_tls12(false), &mut |flight, buf| {
        if flight == 1 {
            let ccs = [20, 3, 3, 0, 1, 1];
            assert_eq!(buf[..6], ccs, "a ChangeCipherSpec");
            buf.splice(6..6, ccs);
        }
    });
    assert_eq!(
        e,
        Error::Local(AlertDescription::BadRecordMac, Reason::RecordMac)
    );
}

#[test]
fn tls12_checks_a_record_type_before_its_length() {
    let (e, out) = refusal(&p256_tls12(false), &mut |flight, buf| {
        if flight == 1 {
            buf.splice(0..0, [99, 3, 3, 0x50, 0]);
        }
    });
    let Error::Local(alert, _) = e else {
        panic!("{e:?} is not a local refusal");
    };
    assert_eq!(alert, AlertDescription::UnexpectedMessage);
    assert!(!out.is_empty(), "a protected alert");
}

#[test]
fn tls12_refuses_a_hello_request_with_a_body() {
    let provider = PROVIDER;
    let (mut s, r) = session(&provider, &mut |_, _, _| {});
    r.expect("the handshake completes");
    let keys = aes128_keys(&s.log.master(), &s.client_random, &s.server_random);
    let request = seal(
        &keys.server_key,
        &keys.server_salt,
        1,
        22,
        &[0, 0, 0, 0, 0, 0, 0, 1],
        &[0, 0, 0, 1, 0],
    );
    let e = feed(&mut s.client, &request, &mut Vec::new()).expect_err("the client refuses");
    assert_eq!(
        e,
        Error::Local(AlertDescription::DecodeError, Reason::Decode)
    );
}
