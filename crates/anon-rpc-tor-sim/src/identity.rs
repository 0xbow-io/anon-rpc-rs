use anon_rpc_tor::cert::CROSS_CERT_PREFIX;
use anon_rpc_tor::channel::{
    CERT_TYPE_IDENTITY_V_SIGNING, CERT_TYPE_RSA_ID_V_IDENTITY, CERT_TYPE_RSA_ID_X509,
    CERT_TYPE_SIGNING_V_TLS,
};
use anon_rpc_tor::handshake::{Ntor3Key, NtorKey};
use anon_rpc_tor::rng::Drbg;
use ed25519::SigningKey;
use x25519::x25519_base;

use crate::keys::RsaKey;

const SECONDS_PER_HOUR: u64 = 3_600;
const KEY_TYPE_ED25519: u8 = 1;
const KEY_TYPE_SHA256_OF_X509: u8 = 3;
const EXT_SIGNED_WITH_ED25519_KEY: u8 = 4;
const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];

pub struct Identity {
    pub ed: SigningKey,
    pub signing: SigningKey,
    pub rsa: RsaKey,
    pub ntor_secret: [u8; 32],
    pub ntor_public: [u8; 32],
    pub previous_ntor: Option<([u8; 32], [u8; 32])>,
    pub tls_digest: [u8; 32],
    pub certs_expire_s: u64,
}

impl Identity {
    pub fn new(rng: &mut Drbg, rsa: RsaKey, certs_expire_s: u64) -> Self {
        let ntor_secret = rng.array::<32>();
        Self {
            ed: SigningKey::from_seed(&rng.array()),
            signing: SigningKey::from_seed(&rng.array()),
            rsa,
            ntor_public: x25519_base(&ntor_secret),
            ntor_secret,
            previous_ntor: None,
            tls_digest: rng.array(),
            certs_expire_s,
        }
    }

    pub fn ed_id(&self) -> [u8; 32] {
        *self.ed.public_key()
    }

    pub fn rsa_id(&self) -> [u8; 20] {
        self.rsa.rsa_id()
    }

    pub fn rotate_ntor(&mut self, rng: &mut Drbg) {
        self.previous_ntor = Some((self.ntor_secret, self.ntor_public));
        self.ntor_secret = rng.array();
        self.ntor_public = x25519_base(&self.ntor_secret);
    }

    pub fn ntor_secret_for(&self, public: &[u8; 32]) -> Option<&[u8; 32]> {
        if *public == self.ntor_public {
            return Some(&self.ntor_secret);
        }
        self.previous_ntor
            .as_ref()
            .filter(|(_, previous)| previous == public)
            .map(|(secret, _)| secret)
    }

    pub fn ntor_key(&self) -> NtorKey {
        NtorKey {
            rsa_id: self.rsa_id(),
            onion_key: self.ntor_public,
        }
    }

    pub fn ntor3_key(&self) -> Ntor3Key {
        Ntor3Key {
            ed_id: self.ed_id(),
            onion_key: self.ntor_public,
        }
    }

    pub fn certs(&self) -> Vec<(u8, Vec<u8>)> {
        let hours =
            u32::try_from(self.certs_expire_s / SECONDS_PER_HOUR).expect("expiry fits in hours");
        vec![
            (CERT_TYPE_RSA_ID_X509, x509(&self.rsa.public_der)),
            (
                CERT_TYPE_IDENTITY_V_SIGNING,
                ed_cert(
                    CERT_TYPE_IDENTITY_V_SIGNING,
                    KEY_TYPE_ED25519,
                    self.signing.public_key(),
                    &self.ed,
                    true,
                    hours,
                ),
            ),
            (
                CERT_TYPE_SIGNING_V_TLS,
                ed_cert(
                    CERT_TYPE_SIGNING_V_TLS,
                    KEY_TYPE_SHA256_OF_X509,
                    &self.tls_digest,
                    &self.signing,
                    false,
                    hours,
                ),
            ),
            (CERT_TYPE_RSA_ID_V_IDENTITY, self.cross_cert(hours)),
        ]
    }

    fn cross_cert(&self, hours: u32) -> Vec<u8> {
        let mut cert = self.ed_id().to_vec();
        cert.extend_from_slice(&hours.to_be_bytes());
        let mut hasher = sha2_hmac::Sha256::new();
        hasher.update(CROSS_CERT_PREFIX);
        hasher.update(&cert);
        let signature = self.rsa.sign_unprefixed(&hasher.finalize());
        cert.push(u8::try_from(signature.len()).expect("a 1024-bit signature"));
        cert.extend_from_slice(&signature);
        cert
    }
}

pub fn certs_body(certs: &[(u8, Vec<u8>)]) -> Vec<u8> {
    let mut body = vec![u8::try_from(certs.len()).expect("a few certificates")];
    for (cert_type, cert) in certs {
        body.push(*cert_type);
        body.extend_from_slice(
            &u16::try_from(cert.len())
                .expect("a short certificate")
                .to_be_bytes(),
        );
        body.extend_from_slice(cert);
    }
    body
}

fn ed_cert(
    cert_type: u8,
    key_type: u8,
    certified: &[u8; 32],
    signer: &SigningKey,
    include_signer: bool,
    hours: u32,
) -> Vec<u8> {
    let mut cert = vec![1, cert_type];
    cert.extend_from_slice(&hours.to_be_bytes());
    cert.push(key_type);
    cert.extend_from_slice(certified);
    if include_signer {
        cert.push(1);
        cert.extend_from_slice(&32u16.to_be_bytes());
        cert.extend_from_slice(&[EXT_SIGNED_WITH_ED25519_KEY, 0]);
        cert.extend_from_slice(signer.public_key());
    } else {
        cert.push(0);
    }
    let signature = signer.sign(&cert).expect("signing succeeds");
    cert.extend_from_slice(&signature);
    cert
}

fn der(tag: u8, contents: &[u8]) -> Vec<u8> {
    let mut out = vec![tag];
    let len = contents.len();
    if len < 0x80 {
        out.push(u8::try_from(len).expect("short"));
    } else if len < 0x100 {
        out.extend_from_slice(&[0x81, u8::try_from(len).expect("one byte")]);
    } else {
        out.push(0x82);
        out.extend_from_slice(&u16::try_from(len).expect("two bytes").to_be_bytes());
    }
    out.extend_from_slice(contents);
    out
}

fn x509(rsa_public_der: &[u8]) -> Vec<u8> {
    let algorithm = der(0x30, &[der(0x06, RSA_ENCRYPTION), der(0x05, &[])].concat());
    let mut bits = vec![0];
    bits.extend_from_slice(rsa_public_der);
    let spki = der(0x30, &[algorithm.clone(), der(0x03, &bits)].concat());
    let name = der(
        0x30,
        &der(
            0x31,
            &der(
                0x30,
                &[der(0x06, &[0x55, 0x04, 0x03]), der(0x0c, b"www.sim.net")].concat(),
            ),
        ),
    );
    let validity = der(
        0x30,
        &[der(0x17, b"200101000000Z"), der(0x17, b"400101000000Z")].concat(),
    );
    let tbs = der(
        0x30,
        &[
            der(0xa0, &der(0x02, &[2])),
            der(0x02, &[1]),
            algorithm.clone(),
            name.clone(),
            validity,
            name,
            spki,
        ]
        .concat(),
    );
    der(0x30, &[tbs, algorithm, der(0x03, &[0, 0])].concat())
}
