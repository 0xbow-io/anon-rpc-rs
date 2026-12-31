pub mod certs;
pub mod kx;

use std::sync::Arc;

use rustls::crypto::{CryptoProvider, SupportedKxGroup, aws_lc_rs};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::{ServerConfig, ServerConnection, SupportedCipherSuite};
use tls_client::prf::PrfProvider;
use tls_client::verify::ServerVerifier;
use tls_client::{CipherSuite, Client, NamedGroup};

pub use certs::{Chain, Key, KeyKind, MtcChain};

pub const NOW: x509_verify::DateTime = x509_verify::DateTime {
    year: 2026,
    month: 12,
    day: 9,
    hour: 12,
    minute: 0,
    second: 0,
};

pub fn entropy(out: &mut [u8]) -> bool {
    ::aws_lc_rs::rand::fill(out).is_ok()
}

pub const FLOOR: tls_client_floor::Floor = tls_client_floor::Floor::new(entropy);

pub const SERVER_NAME: &str = "server.tls-testkit.example";

pub fn rustls_group(g: NamedGroup) -> &'static dyn SupportedKxGroup {
    use aws_lc_rs::kx_group as k;
    match g {
        NamedGroup::Secp256r1 => k::SECP256R1,
        NamedGroup::Secp384r1 => k::SECP384R1,
        NamedGroup::X25519 => k::X25519,
        NamedGroup::X25519MlKem768 => k::X25519MLKEM768,
        NamedGroup::SecP256r1MlKem768 => k::SECP256R1MLKEM768,
        NamedGroup::SecP384r1MlKem1024 => kx::SECP384R1MLKEM1024,
    }
}

pub fn rustls_suite(s: CipherSuite) -> SupportedCipherSuite {
    use aws_lc_rs::cipher_suite as c;
    match s {
        CipherSuite::Aes128GcmSha256 => c::TLS13_AES_128_GCM_SHA256,
        CipherSuite::Aes256GcmSha384 => c::TLS13_AES_256_GCM_SHA384,
        CipherSuite::ChaCha20Poly1305Sha256 => c::TLS13_CHACHA20_POLY1305_SHA256,
    }
}

pub fn rustls_provider(groups: &[NamedGroup], suites: &[CipherSuite]) -> CryptoProvider {
    let mut p = aws_lc_rs::default_provider();
    p.kx_groups = groups.iter().map(|g| rustls_group(*g)).collect();
    p.cipher_suites = suites.iter().map(|s| rustls_suite(*s)).collect();
    p
}

pub fn server_config(
    chain: &Chain,
    groups: &[NamedGroup],
    suites: &[CipherSuite],
    alpn: &[&[u8]],
) -> Arc<ServerConfig> {
    let certs = [chain.leaf.clone(), chain.intermediate.clone()];
    server_config_with(&certs, &chain.leaf_key, groups, suites, alpn)
}

pub fn server_config_with(
    certs: &[Vec<u8>],
    key: &Key,
    groups: &[NamedGroup],
    suites: &[CipherSuite],
    alpn: &[&[u8]],
) -> Arc<ServerConfig> {
    let certs = certs
        .iter()
        .map(|c| CertificateDer::from(c.clone()))
        .collect();
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key.pkcs8.clone()));
    let mut c = ServerConfig::builder_with_provider(Arc::new(rustls_provider(groups, suites)))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("TLS 1.3 with these suites")
        .with_no_client_auth()
        .with_single_cert(certs, key)
        .expect("the generated key matches its certificate");
    c.alpn_protocols = alpn.iter().map(|p| p.to_vec()).collect();
    c.send_tls13_tickets = 0;
    Arc::new(c)
}

pub const MAX_FLIGHTS: usize = 16;

#[derive(Debug)]
pub enum PumpError {
    Client(tls_client::Error),
    Server(rustls::Error),
    Stalled,
}

pub fn exchange<P: PrfProvider, V: ServerVerifier>(
    client: &mut Client<'_, P, V>,
    server: &mut ServerConnection,
    received: &mut Vec<u8>,
) -> Result<bool, PumpError> {
    let mut moved = false;
    while !client.output().is_empty() {
        let n = server
            .read_tls(&mut &client.output()[..])
            .map_err(|_| PumpError::Stalled)?;
        client.consume_output(n);
        server.process_new_packets().map_err(PumpError::Server)?;
        moved = true;
    }
    let mut buf = Vec::new();
    while server.wants_write() {
        server.write_tls(&mut buf).map_err(|_| PumpError::Stalled)?;
    }
    let mut at = 0;
    while at < buf.len() {
        let n = client.input(&buf[at..]).map_err(PumpError::Client)?;
        at += n;
        moved = true;
        let mut chunk = [0u8; 4096];
        loop {
            let r = client.read(&mut chunk).map_err(PumpError::Client)?;
            if r == 0 {
                break;
            }
            received.extend_from_slice(&chunk[..r]);
        }
    }
    Ok(moved)
}

pub fn handshake<P: PrfProvider, V: ServerVerifier>(
    client: &mut Client<'_, P, V>,
    server: &mut ServerConnection,
) -> Result<(), PumpError> {
    let mut flights = 0;
    let mut received = Vec::new();
    while !(client.is_connected() && !server.is_handshaking() && client.output().is_empty()) {
        flights += 1;
        if flights > MAX_FLIGHTS {
            return Err(PumpError::Stalled);
        }
        if !exchange(client, server, &mut received)? && !client.is_connected() {
            return Err(PumpError::Stalled);
        }
    }
    Ok(())
}
