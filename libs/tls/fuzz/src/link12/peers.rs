use std::io::{Read, Write};
#[expect(
    clippy::disallowed_types,
    reason = "the fuzz target builds each identity once per process"
)]
use std::sync::{Arc, OnceLock};

use aws_lc_rs::digest;
use rustls::client::Resumption;
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::crypto::aws_lc_rs::{
    cipher_suite as cs, default_provider, kx_group as kx, sign::any_supported_type,
};
use rustls::crypto::{CryptoProvider, SupportedKxGroup, WebPkiSupportedAlgorithms};
use rustls::pki_types::{
    CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName, SubjectPublicKeyInfoDer,
    UnixTime,
};
use rustls::sign::{CertifiedKey, Signer, SigningKey, SingleCertAndKey};
use rustls::{
    ClientConfig, ClientConnection, DigitallySignedStruct, ServerConfig, ServerConnection,
    SignatureAlgorithm, SignatureScheme, SupportedCipherSuite, SupportedProtocolVersion,
};
use tls_client::prf::PrfProvider;
use tls_client::{Error, LinkClient, LinkConfig, LinkVerifier};
use tls_testkit::{Chain, Key, KeyKind, NOW};

use crate::link12::scenario::{Scenario, Versions};
use crate::wire::ct;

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

struct Identity {
    kind: KeyKind,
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

pub(crate) fn server_config(sc: &Scenario) -> Arc<ServerConfig> {
    let (kind, scheme) = signing(sc);
    let id = identities()
        .iter()
        .find(|i| i.kind == kind)
        .expect("an identity per kind");
    let mut provider = default_provider();
    provider.cipher_suites = server_suites(sc, kind);
    provider.kx_groups = vec![GROUPS[sc.group]];
    let der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(id.key.pkcs8.clone()));
    let inner = any_supported_type(&der).expect("the key loads");
    let signing = Arc::new(Pinned { inner, scheme });
    let mut certified = CertifiedKey::new(vec![CertificateDer::from(id.leaf.clone())], signing);
    if sc.ocsp {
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
    Arc::new(c)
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

pub(crate) fn client_config() -> Arc<ClientConfig> {
    let mut p: CryptoProvider = default_provider();
    p.cipher_suites = SUITES_13
        .into_iter()
        .chain(ECDSA_SUITES)
        .chain(RSA_SUITES)
        .copied()
        .collect();
    p.kx_groups = GROUPS.to_vec();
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
}

pub(crate) trait Side {
    fn take_output(&mut self) -> Vec<u8>;
    fn feed(&mut self, data: &[u8]) -> Result<(), Fault>;
    fn connected(&self) -> bool;
    fn negotiated(&self) -> Negotiated;
    fn received(&mut self) -> Vec<u8>;
    fn send(&mut self, data: &[u8]) -> bool;
}

pub(crate) struct Ours<'c, P: PrfProvider> {
    client: LinkClient<'c, P, LinkVerifier>,
    read: Vec<u8>,
}

impl<'c, P: PrfProvider> Ours<'c, P> {
    pub(crate) fn new(provider: &'c P) -> Self {
        let config = LinkConfig {
            verifier: LinkVerifier::new(),
            time: NOW,
        };
        let client =
            LinkClient::new(provider, config, HOSTNAME.as_bytes()).expect("the client starts");
        Self {
            client,
            read: Vec::new(),
        }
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

impl<P: PrfProvider> Side for Ours<'_, P> {
    fn take_output(&mut self) -> Vec<u8> {
        let out = self.client.output().to_vec();
        self.client.consume_output(out.len());
        out
    }

    fn feed(&mut self, mut data: &[u8]) -> Result<(), Fault> {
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

    fn connected(&self) -> bool {
        self.client.is_connected()
    }

    fn negotiated(&self) -> Negotiated {
        Negotiated {
            version: self.client.version().unwrap_or(0),
            suite: self.client.cipher_suite().unwrap_or(0),
            group: self
                .client
                .negotiated_group()
                .map_or(0, tls_client::NamedGroup::code),
            leaf: self.client.verifier().leaf_sha256(),
        }
    }

    fn received(&mut self) -> Vec<u8> {
        let _ = self.drain();
        core::mem::take(&mut self.read)
    }

    fn send(&mut self, data: &[u8]) -> bool {
        self.client.write(data).is_ok_and(|n| n == data.len())
    }
}

pub(crate) struct Theirs(pub(crate) ClientConnection);

impl Theirs {
    pub(crate) fn new(config: Arc<ClientConfig>) -> Self {
        let name = ServerName::try_from(HOSTNAME).expect("a DNS name");
        Self(ClientConnection::new(config, name).expect("rustls starts"))
    }
}

impl Side for Theirs {
    fn take_output(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        for _ in 0..MAX_PASSES {
            if !self.0.wants_write() {
                return out;
            }
            self.0.write_tls(&mut out).expect("writes to a vector");
        }
        panic!("the write made no progress in {MAX_PASSES} passes")
    }

    fn feed(&mut self, mut data: &[u8]) -> Result<(), Fault> {
        for _ in 0..MAX_PASSES {
            if data.is_empty() {
                return Ok(());
            }
            match self.0.read_tls(&mut data) {
                Ok(0) => return Ok(()),
                Ok(_) => {}
                Err(_) => return Err(Fault::Sent(None)),
            }
            match self.0.process_new_packets() {
                Ok(_) => {}
                Err(rustls::Error::AlertReceived(a)) => return Err(Fault::Received(u8::from(a))),
                Err(_) => return Err(Fault::Sent(None)),
            }
        }
        panic!("the feed made no progress in {MAX_PASSES} passes")
    }

    fn connected(&self) -> bool {
        !self.0.is_handshaking()
    }

    fn negotiated(&self) -> Negotiated {
        Negotiated {
            version: self.0.protocol_version().map_or(0, u16::from),
            suite: self
                .0
                .negotiated_cipher_suite()
                .map_or(0, |s| u16::from(s.suite())),
            group: self
                .0
                .negotiated_key_exchange_group()
                .map_or(0, |g| u16::from(g.name())),
            leaf: self
                .0
                .peer_certificates()
                .and_then(|c| c.first())
                .map(|c| sha256(c)),
        }
    }

    fn received(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        let _ = self.0.reader().read_to_end(&mut out);
        out
    }

    fn send(&mut self, data: &[u8]) -> bool {
        self.0.writer().write_all(data).is_ok()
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
