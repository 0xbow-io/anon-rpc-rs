use std::io::{Read, Write};
#[expect(
    clippy::disallowed_types,
    reason = "the fuzz target builds each identity once per process"
)]
use std::sync::{Arc, OnceLock};

use aws_lc_rs::digest;
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::client::{Resumption, WebPkiServerVerifier};
use rustls::crypto::aws_lc_rs::{
    cipher_suite as cs, default_provider, kx_group as kx, sign::any_supported_type,
};
use rustls::crypto::{CryptoProvider, SupportedKxGroup, WebPkiSupportedAlgorithms};
use rustls::pki_types::{
    CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName, SubjectPublicKeyInfoDer,
    UnixTime,
};
use rustls::sign::{CertifiedKey, Signer, SigningKey, SingleCertAndKey};
use rustls::time_provider::TimeProvider;
use rustls::{
    ClientConfig, ClientConnection, DigitallySignedStruct, RootCertStore, ServerConfig,
    ServerConnection, SignatureAlgorithm, SignatureScheme, SupportedCipherSuite,
    SupportedProtocolVersion,
};
use tls_client::codec::Reader;
use tls_client::prf::PrfProvider;
use tls_client::roots::Roots;
use tls_client::{
    CipherSuite, Client, Config, Error, LinkClient, LinkConfig, LinkVerifier, NamedGroup,
};
use tls_testkit::{Chain, Key, KeyKind, NOW};

use crate::link12::scenario::{Scenario, Target, Versions};
use crate::wire::{ct, ht};

pub(crate) const HOSTNAME: &str = "www.q7xk2mfa0bz3e.net";
const MAX_PASSES: usize = 1 << 12;
const CHUNK: usize = 4_096;

static ONLY_12: &[&SupportedProtocolVersion] = &[&rustls::version::TLS12];
static ONLY_13: &[&SupportedProtocolVersion] = &[&rustls::version::TLS13];
static BOTH: &[&SupportedProtocolVersion] = &[&rustls::version::TLS13, &rustls::version::TLS12];

const SCHEMES: [SignatureScheme; 9] = [
    SignatureScheme::ECDSA_NISTP384_SHA384,
    SignatureScheme::ECDSA_NISTP256_SHA256,
    SignatureScheme::ED25519,
    SignatureScheme::RSA_PSS_SHA512,
    SignatureScheme::RSA_PSS_SHA384,
    SignatureScheme::RSA_PSS_SHA256,
    SignatureScheme::RSA_PKCS1_SHA512,
    SignatureScheme::RSA_PKCS1_SHA384,
    SignatureScheme::RSA_PKCS1_SHA256,
];
const SIGNINGS: [(KeyKind, SignatureScheme); 9] = [
    (KeyKind::EcdsaP256, SignatureScheme::ECDSA_NISTP256_SHA256),
    (KeyKind::EcdsaP384, SignatureScheme::ECDSA_NISTP384_SHA384),
    (KeyKind::Ed25519, SignatureScheme::ED25519),
    (KeyKind::Rsa2048, SignatureScheme::RSA_PSS_SHA256),
    (KeyKind::Rsa2048, SignatureScheme::RSA_PSS_SHA384),
    (KeyKind::Rsa2048, SignatureScheme::RSA_PSS_SHA512),
    (KeyKind::Rsa2048, SignatureScheme::RSA_PKCS1_SHA256),
    (KeyKind::Rsa2048, SignatureScheme::RSA_PKCS1_SHA384),
    (KeyKind::Rsa2048, SignatureScheme::RSA_PKCS1_SHA512),
];
const PSS_OR_BETTER: usize = 6;
const KINDS: [KeyKind; 4] = [
    KeyKind::EcdsaP256,
    KeyKind::EcdsaP384,
    KeyKind::Ed25519,
    KeyKind::Rsa2048,
];
const ECDSA_SUITES: [&SupportedCipherSuite; 3] = [
    &cs::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
    &cs::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
    &cs::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
];
const RSA_SUITES: [&SupportedCipherSuite; 3] = [
    &cs::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
    &cs::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
    &cs::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
];
const SUITES_13: [&SupportedCipherSuite; 3] = [
    &cs::TLS13_AES_256_GCM_SHA384,
    &cs::TLS13_AES_128_GCM_SHA256,
    &cs::TLS13_CHACHA20_POLY1305_SHA256,
];
const GROUPS: [&dyn SupportedKxGroup; 3] = [kx::X25519, kx::SECP256R1, kx::SECP384R1];

pub(crate) const OCSP_RESPONSE: &[u8] = b"an OCSP response";
const ALPN: &[u8] = b"http/1.1";
const WEB_ALPN: [&[u8]; 2] = [b"h2", ALPN];
const WEB_GROUPS: [NamedGroup; 3] = [
    NamedGroup::X25519,
    NamedGroup::Secp256r1,
    NamedGroup::Secp384r1,
];
const WEB_SHARES: [NamedGroup; 1] = [NamedGroup::X25519];
const LONG_A: [u8; 255] = [b'a'; 255];
const LONG_B: [u8; 255] = [b'b'; 255];
const LONG_C: [u8; 255] = [b'c'; 255];
const HELD_ALPN: [&[u8]; 5] = [b"h2", ALPN, &LONG_A, &LONG_B, &LONG_C];
const NOW_UNIX_S: u64 = 1_796_817_600;

struct Identity {
    kind: KeyKind,
    root: Vec<u8>,
    intermediate: Vec<u8>,
    leaf: Vec<u8>,
    key: Key,
}

fn identities() -> &'static [Identity] {
    #[expect(
        clippy::disallowed_types,
        reason = "the fuzz target builds each identity once per process"
    )]
    static IDS: OnceLock<Vec<Identity>> = OnceLock::new();
    IDS.get_or_init(|| {
        KINDS
            .into_iter()
            .map(|kind| {
                let chain = Chain::generate(kind, kind, HOSTNAME);
                Identity {
                    kind,
                    root: chain.root,
                    intermediate: chain.intermediate,
                    leaf: chain.leaf,
                    key: chain.leaf_key,
                }
            })
            .collect()
    })
}

#[derive(Debug)]
struct Pinned {
    inner: Arc<dyn SigningKey>,
    scheme: SignatureScheme,
}

impl SigningKey for Pinned {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn Signer>> {
        if !offered.contains(&self.scheme) {
            return None;
        }
        self.inner.choose_scheme(&[self.scheme])
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        self.inner.public_key()
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        self.inner.algorithm()
    }
}

fn signing(sc: &Scenario) -> (KeyKind, SignatureScheme) {
    let n = match sc.versions {
        Versions::Tls12 => SIGNINGS.len(),
        Versions::Tls13 | Versions::Both => PSS_OR_BETTER,
    };
    SIGNINGS[sc.signing % n]
}

fn server_suites(sc: &Scenario, kind: KeyKind) -> Vec<SupportedCipherSuite> {
    let twelve = if kind == KeyKind::Rsa2048 {
        RSA_SUITES
    } else {
        ECDSA_SUITES
    };
    match sc.versions {
        Versions::Tls12 => vec![*twelve[sc.suite]],
        Versions::Tls13 => vec![*SUITES_13[sc.suite]],
        Versions::Both => vec![*SUITES_13[sc.suite], *twelve[sc.suite]],
    }
}

fn identity(sc: &Scenario) -> &'static Identity {
    let (kind, _) = signing(sc);
    identities()
        .iter()
        .find(|i| i.kind == kind)
        .expect("an identity per kind")
}

pub(crate) fn root(sc: &Scenario) -> &'static [u8] {
    &identity(sc).root
}

pub(crate) fn foreign_root(sc: &Scenario) -> &'static [u8] {
    let own = identity(sc).kind;
    let other = identities()
        .iter()
        .find(|i| i.kind != own)
        .expect("more than one identity");
    &other.root
}

pub(crate) fn server_config(sc: &Scenario, target: Target) -> Arc<ServerConfig> {
    let (kind, scheme) = signing(sc);
    let id = identity(sc);
    let mut provider = default_provider();
    provider.cipher_suites = server_suites(sc, kind);
    provider.kx_groups = vec![GROUPS[sc.group]];
    let der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(id.key.pkcs8.clone()));
    let inner = any_supported_type(&der).expect("the key loads");
    let signing = Arc::new(Pinned { inner, scheme });
    let mut chain = vec![CertificateDer::from(id.leaf.clone())];
    if target == Target::Web {
        chain.push(CertificateDer::from(id.intermediate.clone()));
    }
    let mut certified = CertifiedKey::new(chain, signing);
    if sc.ocsp && target == Target::Link {
        certified.ocsp = Some(OCSP_RESPONSE.to_vec());
    }
    let versions = match sc.versions {
        Versions::Tls12 => ONLY_12,
        Versions::Tls13 => ONLY_13,
        Versions::Both => BOTH,
    };
    let mut c = ServerConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(versions)
        .expect("versions")
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(SingleCertAndKey::from(certified)));
    c.send_tls13_tickets = 0;
    if target == Target::Web {
        c.alpn_protocols = vec![ALPN.to_vec()];
    }
    Arc::new(c)
}

#[derive(Debug)]
struct Fixed;

impl TimeProvider for Fixed {
    fn current_time(&self) -> Option<UnixTime> {
        Some(UnixTime::since_unix_epoch(core::time::Duration::from_secs(
            NOW_UNIX_S,
        )))
    }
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
        SCHEMES.to_vec()
    }
}

fn oracle_provider() -> CryptoProvider {
    let mut p: CryptoProvider = default_provider();
    p.cipher_suites = SUITES_13
        .into_iter()
        .chain(ECDSA_SUITES)
        .chain(RSA_SUITES)
        .copied()
        .collect();
    p.kx_groups = GROUPS.to_vec();
    p
}

pub(crate) fn client_config() -> Arc<ClientConfig> {
    let p = oracle_provider();
    let algorithms = p.signature_verification_algorithms;
    let mut c = ClientConfig::builder_with_provider(Arc::new(p))
        .with_protocol_versions(BOTH)
        .expect("versions")
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(AnyCertificate(algorithms)))
        .with_no_client_auth();
    c.resumption = Resumption::disabled();
    c.require_ems = true;
    Arc::new(c)
}

pub(crate) fn web_client_config(root: &[u8]) -> Arc<ClientConfig> {
    let p = Arc::new(oracle_provider());
    let mut store = RootCertStore::empty();
    store
        .add(CertificateDer::from(root.to_vec()))
        .expect("the root loads");
    let verifier = WebPkiServerVerifier::builder_with_provider(Arc::new(store), p.clone())
        .build()
        .expect("the verifier builds");
    let mut c = ClientConfig::builder_with_details(p, Arc::new(Fixed))
        .with_protocol_versions(BOTH)
        .expect("versions")
        .with_webpki_verifier(verifier)
        .with_no_client_auth();
    c.resumption = Resumption::disabled();
    c.require_ems = true;
    c.alpn_protocols = WEB_ALPN.iter().map(|p| p.to_vec()).collect();
    Arc::new(c)
}

pub(crate) fn sha256(b: &[u8]) -> [u8; 32] {
    digest::digest(&digest::SHA256, b)
        .as_ref()
        .try_into()
        .expect("32 octets")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fault {
    Sent(Option<u8>),
    Received(u8),
}

pub(crate) struct Negotiated {
    pub(crate) version: u16,
    pub(crate) suite: u16,
    pub(crate) group: u16,
    pub(crate) leaf: Option<[u8; 32]>,
    pub(crate) alpn: Option<Vec<u8>>,
}

pub(crate) trait Side {
    fn take_output(&mut self) -> Vec<u8>;
    fn feed(&mut self, data: &[u8]) -> Result<(), Fault>;
    fn connected(&self) -> bool;
    fn negotiated(&self) -> Negotiated;
    fn received(&mut self) -> Vec<u8>;
    fn send(&mut self, data: &[u8]) -> bool;
}

pub(crate) trait Under {
    fn output(&self) -> &[u8];
    fn consume_output(&mut self, n: usize);
    fn input(&mut self, data: &[u8]) -> Result<usize, Error>;
    fn read(&mut self, out: &mut [u8]) -> Result<usize, Error>;
    fn write(&mut self, data: &[u8]) -> Result<usize, Error>;
    fn is_connected(&self) -> bool;
    fn negotiated(&self) -> Negotiated;
}

impl<P: PrfProvider> Under for LinkClient<'_, P, LinkVerifier> {
    fn output(&self) -> &[u8] {
        LinkClient::output(self)
    }

    fn consume_output(&mut self, n: usize) {
        LinkClient::consume_output(self, n);
    }

    fn input(&mut self, data: &[u8]) -> Result<usize, Error> {
        LinkClient::input(self, data)
    }

    fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        LinkClient::read(self, out)
    }

    fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        LinkClient::write(self, data)
    }

    fn is_connected(&self) -> bool {
        LinkClient::is_connected(self)
    }

    fn negotiated(&self) -> Negotiated {
        Negotiated {
            version: self.version().unwrap_or(0),
            suite: self.cipher_suite().unwrap_or(0),
            group: self.negotiated_group().map_or(0, NamedGroup::code),
            leaf: self.verifier().leaf_sha256(),
            alpn: None,
        }
    }
}

impl<P: PrfProvider> Under for Client<'_, P, Arc<Roots>> {
    fn output(&self) -> &[u8] {
        Client::output(self)
    }

    fn consume_output(&mut self, n: usize) {
        Client::consume_output(self, n);
    }

    fn input(&mut self, data: &[u8]) -> Result<usize, Error> {
        Client::input(self, data)
    }

    fn read(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        Client::read(self, out)
    }

    fn write(&mut self, data: &[u8]) -> Result<usize, Error> {
        Client::write(self, data)
    }

    fn is_connected(&self) -> bool {
        Client::is_connected(self)
    }

    fn negotiated(&self) -> Negotiated {
        Negotiated {
            version: self.version().unwrap_or(0),
            suite: self.suite_code().unwrap_or(0),
            group: self.negotiated_group().map_or(0, NamedGroup::code),
            leaf: None,
            alpn: self.alpn_protocol().map(<[u8]>::to_vec),
        }
    }
}

pub(crate) struct Ours<C: Under> {
    client: C,
    read: Vec<u8>,
    hello: Option<Vec<u8>>,
    hold: bool,
    held: usize,
}

pub(crate) fn link<P: PrfProvider>(provider: &P) -> Ours<LinkClient<'_, P, LinkVerifier>> {
    let config = LinkConfig {
        verifier: LinkVerifier::new(),
        time: NOW,
    };
    let client = LinkClient::new(provider, config, HOSTNAME.as_bytes()).expect("the client starts");
    Ours {
        client,
        read: Vec::new(),
        hello: None,
        hold: false,
        held: 0,
    }
}

pub(crate) fn web<'c, P: PrfProvider>(
    provider: &'c P,
    root: &[u8],
    hold: bool,
) -> Ours<Client<'c, P, Arc<Roots>>> {
    let mut roots = Roots::new();
    roots.add(root.to_vec()).expect("the root loads");
    let config = Config {
        cipher_suites: &CipherSuite::ALL,
        groups: &WEB_GROUPS,
        key_shares: &WEB_SHARES,
        alpn: if hold { &HELD_ALPN } else { &WEB_ALPN },
        verifier: Arc::new(roots),
        time: NOW,
    };
    let name = tls_client::ServerName::Dns(HOSTNAME.as_bytes());
    let client = Client::with_tls12(provider, config, name, None).expect("the client starts");
    Ours {
        client,
        read: Vec::new(),
        hello: None,
        hold,
        held: 0,
    }
}

impl<C: Under> Ours<C> {
    fn feed_all(&mut self, mut data: &[u8]) -> Result<(), Fault> {
        for _ in 0..MAX_PASSES {
            if data.is_empty() {
                return Ok(());
            }
            let before = self.read.len();
            let n = self.client.input(data).map_err(fault)?;
            self.drain().map_err(fault)?;
            if n == 0 && self.read.len() == before {
                return Ok(());
            }
            data = &data[n..];
        }
        panic!("the feed made no progress in {MAX_PASSES} passes")
    }

    fn drain(&mut self) -> Result<(), Error> {
        let mut chunk = [0u8; CHUNK];
        for _ in 0..MAX_PASSES {
            let n = self.client.read(&mut chunk)?;
            if n == 0 {
                return Ok(());
            }
            self.read.extend_from_slice(&chunk[..n]);
        }
        panic!("the read made no progress in {MAX_PASSES} passes")
    }
}

fn fault(e: Error) -> Fault {
    match e {
        Error::Peer(a) => Fault::Received(a.code()),
        Error::Closed => Fault::Received(0),
        e => Fault::Sent(e.alert().map(tls_client::AlertDescription::code)),
    }
}

fn client_hellos(out: &[u8]) -> Vec<Vec<u8>> {
    let mut hs = Vec::new();
    let mut at = 0;
    for _ in 0..MAX_PASSES {
        if out.len() - at < 5 {
            break;
        }
        let len = usize::from(u16::from_be_bytes([out[at + 3], out[at + 4]]));
        let end = (at + 5 + len).min(out.len());
        match out[at] {
            ct::HANDSHAKE => hs.extend_from_slice(&out[at + 5..end]),
            ct::CHANGE_CIPHER_SPEC if at > 0 => break,
            _ => {}
        }
        at = end;
    }
    let mut hellos = Vec::new();
    let mut i = 0;
    for _ in 0..MAX_PASSES {
        if hs.len() - i < 4 {
            break;
        }
        let len =
            (usize::from(hs[i + 1]) << 16) | (usize::from(hs[i + 2]) << 8) | usize::from(hs[i + 3]);
        let end = (i + 4 + len).min(hs.len());
        if hs[i] == ht::CLIENT_HELLO {
            hellos.push(hs[i..end].to_vec());
        }
        i = end;
    }
    hellos
}

type Extensions = Vec<(u16, Vec<u8>)>;

fn hello_parts(ch: &[u8]) -> (Vec<u8>, Extensions) {
    let body = &ch[4..];
    let mut r = Reader::new(body);
    let fixed = r.take(34).is_ok()
        && r.vector(1, 0, 32).is_ok()
        && r.vector(2, 2, 0xfffe).is_ok()
        && r.vector(1, 1, 255).is_ok();
    assert!(fixed, "a ClientHello decodes");
    let head = body[..r.position()].to_vec();
    let mut list = Reader::new(r.vector(2, 0, 0xffff).expect("its extensions decode"));
    let mut exts = Vec::new();
    for _ in 0..MAX_PASSES {
        if list.is_empty() {
            break;
        }
        let t = list.u16().expect("an extension type");
        let e = list.vector(2, 0, 0xffff).expect("an extension body");
        exts.push((t, e.to_vec()));
    }
    (head, exts)
}

fn assert_retry_hello(first: &[u8], second: &[u8]) {
    let kept = |e: &(u16, Vec<u8>)| !matches!(e.0, 21 | 41 | 42 | 44 | 51);
    let (a, ea) = hello_parts(first);
    let (b, eb) = hello_parts(second);
    let ea: Vec<_> = ea.into_iter().filter(kept).collect();
    let eb: Vec<_> = eb.into_iter().filter(kept).collect();
    assert!(
        a == b && ea == eb,
        "the second ClientHello changes more than RFC 8446 section 4.1.2 allows: {:?} then {:?}",
        ea.iter().map(|e| e.0).collect::<Vec<_>>(),
        eb.iter().map(|e| e.0).collect::<Vec<_>>()
    );
}

impl<C: Under> Side for Ours<C> {
    fn take_output(&mut self) -> Vec<u8> {
        let all = self.client.output();
        let out = all[self.held..].to_vec();
        if self.hold {
            self.held = all.len();
        } else {
            self.client.consume_output(all.len());
        }
        for ch in client_hellos(&out) {
            match &self.hello {
                None => self.hello = Some(ch),
                Some(first) => assert_retry_hello(first, &ch),
            }
        }
        out
    }

    fn feed(&mut self, data: &[u8]) -> Result<(), Fault> {
        let fed = self.feed_all(data);
        if self.hold {
            self.client.consume_output(self.held);
            self.held = 0;
            self.hold = false;
        }
        fed
    }

    fn connected(&self) -> bool {
        self.client.is_connected()
    }

    fn negotiated(&self) -> Negotiated {
        self.client.negotiated()
    }

    fn received(&mut self) -> Vec<u8> {
        let _ = self.drain();
        core::mem::take(&mut self.read)
    }

    fn send(&mut self, data: &[u8]) -> bool {
        self.client.write(data).is_ok_and(|n| n == data.len())
    }
}

pub(crate) struct Theirs {
    connection: ClientConnection,
    target: Target,
}

impl Theirs {
    pub(crate) fn new(target: Target, config: Arc<ClientConfig>) -> Self {
        let name = ServerName::try_from(HOSTNAME).expect("a DNS name");
        Self {
            connection: ClientConnection::new(config, name).expect("rustls starts"),
            target,
        }
    }
}

impl Side for Theirs {
    fn take_output(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        for _ in 0..MAX_PASSES {
            if !self.connection.wants_write() {
                return out;
            }
            self.connection
                .write_tls(&mut out)
                .expect("writes to a vector");
        }
        panic!("the write made no progress in {MAX_PASSES} passes")
    }

    fn feed(&mut self, mut data: &[u8]) -> Result<(), Fault> {
        for _ in 0..MAX_PASSES {
            if data.is_empty() {
                return Ok(());
            }
            match self.connection.read_tls(&mut data) {
                Ok(0) => return Ok(()),
                Ok(_) => {}
                Err(_) => return Err(Fault::Sent(None)),
            }
            match self.connection.process_new_packets() {
                Ok(_) => {}
                Err(rustls::Error::AlertReceived(a)) => return Err(Fault::Received(u8::from(a))),
                Err(_) => return Err(Fault::Sent(None)),
            }
        }
        panic!("the feed made no progress in {MAX_PASSES} passes")
    }

    fn connected(&self) -> bool {
        !self.connection.is_handshaking()
    }

    fn negotiated(&self) -> Negotiated {
        Negotiated {
            version: self.connection.protocol_version().map_or(0, u16::from),
            suite: self
                .connection
                .negotiated_cipher_suite()
                .map_or(0, |s| u16::from(s.suite())),
            group: self
                .connection
                .negotiated_key_exchange_group()
                .map_or(0, |g| u16::from(g.name())),
            leaf: self
                .connection
                .peer_certificates()
                .and_then(|c| c.first())
                .filter(|_| self.target == Target::Link)
                .map(|c| sha256(c)),
            alpn: self.connection.alpn_protocol().map(<[u8]>::to_vec),
        }
    }

    fn received(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        let _ = self.connection.reader().read_to_end(&mut out);
        out
    }

    fn send(&mut self, data: &[u8]) -> bool {
        self.connection.writer().write_all(data).is_ok()
    }
}

pub(crate) fn to_server(
    server: &mut ServerConnection,
    mut data: &[u8],
) -> Result<(), rustls::Error> {
    for _ in 0..MAX_PASSES {
        if data.is_empty() {
            return Ok(());
        }
        if server.read_tls(&mut data).expect("the server reads") == 0 {
            return Ok(());
        }
        server.process_new_packets()?;
    }
    panic!("the server made no progress in {MAX_PASSES} passes")
}

pub(crate) fn from_server(server: &mut ServerConnection) -> Vec<u8> {
    let mut out = Vec::new();
    for _ in 0..MAX_PASSES {
        if !server.wants_write() {
            return out;
        }
        server.write_tls(&mut out).expect("the server writes");
    }
    panic!("the server made no progress in {MAX_PASSES} passes")
}

pub(crate) fn plaintext_alert(out: &[u8]) -> Option<u8> {
    crate::wire::records(out)
        .into_iter()
        .find(|(t, body)| *t == ct::ALERT && body.len() == 2)
        .map(|(_, body)| body[1])
}
