#[expect(
    clippy::disallowed_types,
    reason = "each generated chain takes its CA names from one counter"
)]
use std::sync::atomic::{AtomicUsize, Ordering};

use aws_lc_rs::encoding::{AsDer, Pkcs8V1Der, PublicKeyX509Der};
use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::rsa::KeySize;
use aws_lc_rs::signature::{self, KeyPair};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyKind {
    Ed25519,
    EcdsaP256,
    EcdsaP384,
    Rsa2048,
    MlDsa44,
    MlDsa65,
    MlDsa87,
}

impl KeyKind {
    pub const ALL: [Self; 7] = [
        Self::Ed25519,
        Self::EcdsaP256,
        Self::EcdsaP384,
        Self::Rsa2048,
        Self::MlDsa44,
        Self::MlDsa65,
        Self::MlDsa87,
    ];
}

pub struct Key {
    pub kind: KeyKind,
    pub pkcs8: Vec<u8>,
    pub spki: Vec<u8>,
}

mod tag {
    pub const INTEGER: u8 = 0x02;
    pub const BIT_STRING: u8 = 0x03;
    pub const OCTET_STRING: u8 = 0x04;
    pub const NULL: u8 = 0x05;
    pub const OID: u8 = 0x06;
    pub const UTF8_STRING: u8 = 0x0c;
    pub const UTC_TIME: u8 = 0x17;
    pub const SEQUENCE: u8 = 0x30;
    pub const SET: u8 = 0x31;
}

pub fn tlv(t: u8, contents: &[u8]) -> Vec<u8> {
    let mut out = vec![t];
    let len = contents.len();
    if len < 0x80 {
        out.push(u8::try_from(len).expect("short form"));
    } else {
        let octets = len.to_be_bytes();
        let skip = octets.iter().take_while(|&&b| b == 0).count();
        out.push(0x80 | u8::try_from(octets.len() - skip).expect("at most 8"));
        out.extend(&octets[skip..]);
    }
    out.extend(contents);
    out
}

fn seq(parts: &[&[u8]]) -> Vec<u8> {
    tlv(tag::SEQUENCE, &parts.concat())
}

fn oid(o: &[u8]) -> Vec<u8> {
    tlv(tag::OID, o)
}

fn bits(b: &[u8]) -> Vec<u8> {
    let mut v = vec![0];
    v.extend(b);
    tlv(tag::BIT_STRING, &v)
}

const OID_ED25519: &[u8] = &[0x2b, 0x65, 0x70];
const OID_ECDSA_SHA256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];
const OID_ECDSA_SHA384: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];
const OID_EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
const OID_P256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
const OID_P384: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x22];
const OID_SHA256_RSA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b];
const OID_CN: &[u8] = &[0x55, 0x04, 0x03];
const OID_BASIC_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x13];
const OID_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x0f];
const OID_EXT_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x25];
const OID_SAN: &[u8] = &[0x55, 0x1d, 0x11];
const OID_SERVER_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01];

const fn ml_dsa_oid(last: u8) -> [u8; 9] {
    [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, last]
}

fn ml_dsa_alg(kind: KeyKind) -> &'static signature::PqdsaSigningAlgorithm {
    match kind {
        KeyKind::MlDsa44 => &signature::ML_DSA_44_SIGNING,
        KeyKind::MlDsa65 => &signature::ML_DSA_65_SIGNING,
        _ => &signature::ML_DSA_87_SIGNING,
    }
}

fn ml_dsa_last(kind: KeyKind) -> u8 {
    match kind {
        KeyKind::MlDsa44 => 17,
        KeyKind::MlDsa65 => 18,
        _ => 19,
    }
}

impl Key {
    pub fn generate(kind: KeyKind) -> Self {
        let (pkcs8, spki) = match kind {
            KeyKind::Ed25519 => {
                let k = signature::Ed25519KeyPair::generate().expect("Ed25519 key");
                let spki = seq(&[&seq(&[&oid(OID_ED25519)]), &bits(k.public_key().as_ref())]);
                (k.to_pkcs8v1().expect("PKCS #8").as_ref().to_vec(), spki)
            }
            KeyKind::EcdsaP256 | KeyKind::EcdsaP384 => {
                let (alg, curve) = if kind == KeyKind::EcdsaP256 {
                    (&signature::ECDSA_P256_SHA256_ASN1_SIGNING, OID_P256)
                } else {
                    (&signature::ECDSA_P384_SHA384_ASN1_SIGNING, OID_P384)
                };
                let k = signature::EcdsaKeyPair::generate(alg).expect("ECDSA key");
                let alg_id = seq(&[&oid(OID_EC_PUBLIC_KEY), &oid(curve)]);
                let spki = seq(&[&alg_id, &bits(k.public_key().as_ref())]);
                (k.to_pkcs8v1().expect("PKCS #8").as_ref().to_vec(), spki)
            }
            KeyKind::Rsa2048 => {
                let k = signature::RsaKeyPair::generate(KeySize::Rsa2048).expect("RSA key");
                let p8: Pkcs8V1Der<'_> = k.as_der().expect("PKCS #8");
                let spki: PublicKeyX509Der<'_> = k.public_key().as_der().expect("SPKI");
                (p8.as_ref().to_vec(), spki.as_ref().to_vec())
            }
            KeyKind::MlDsa44 | KeyKind::MlDsa65 | KeyKind::MlDsa87 => {
                let k = signature::PqdsaKeyPair::generate(ml_dsa_alg(kind)).expect("ML-DSA key");
                let o = ml_dsa_oid(ml_dsa_last(kind));
                let spki = seq(&[&seq(&[&oid(&o)]), &bits(k.public_key().as_ref())]);
                (k.to_pkcs8v1().expect("PKCS #8").as_ref().to_vec(), spki)
            }
        };
        Self { kind, pkcs8, spki }
    }

    fn signature_algorithm(&self) -> Vec<u8> {
        match self.kind {
            KeyKind::Ed25519 => seq(&[&oid(OID_ED25519)]),
            KeyKind::EcdsaP256 => seq(&[&oid(OID_ECDSA_SHA256)]),
            KeyKind::EcdsaP384 => seq(&[&oid(OID_ECDSA_SHA384)]),
            KeyKind::Rsa2048 => seq(&[&oid(OID_SHA256_RSA), &tlv(tag::NULL, &[])]),
            k => seq(&[&oid(&ml_dsa_oid(ml_dsa_last(k)))]),
        }
    }

    fn sign(&self, msg: &[u8]) -> Vec<u8> {
        let rng = SystemRandom::new();
        match self.kind {
            KeyKind::Ed25519 => signature::Ed25519KeyPair::from_pkcs8(&self.pkcs8)
                .expect("own key")
                .sign(msg)
                .as_ref()
                .to_vec(),
            KeyKind::EcdsaP256 | KeyKind::EcdsaP384 => {
                let alg = if self.kind == KeyKind::EcdsaP256 {
                    &signature::ECDSA_P256_SHA256_ASN1_SIGNING
                } else {
                    &signature::ECDSA_P384_SHA384_ASN1_SIGNING
                };
                let k = signature::EcdsaKeyPair::from_pkcs8(alg, &self.pkcs8).expect("own key");
                k.sign(&rng, msg).expect("signs").as_ref().to_vec()
            }
            KeyKind::Rsa2048 => {
                let k = signature::RsaKeyPair::from_pkcs8(&self.pkcs8).expect("own key");
                let mut sig = vec![0; k.public_modulus_len()];
                k.sign(&signature::RSA_PKCS1_SHA256, &rng, msg, &mut sig)
                    .expect("signs");
                sig
            }
            kind => {
                let alg = ml_dsa_alg(kind);
                let k = signature::PqdsaKeyPair::from_pkcs8(alg, &self.pkcs8).expect("own key");
                let mut sig = vec![0; alg.signature_len()];
                let n = k.sign(msg, &mut sig).expect("signs");
                sig.truncate(n);
                sig
            }
        }
    }
}

fn name(cn: &str) -> Vec<u8> {
    let atv = seq(&[&oid(OID_CN), &tlv(tag::UTF8_STRING, cn.as_bytes())]);
    seq(&[&tlv(tag::SET, &atv)])
}

fn extension(id: &[u8], critical: bool, value: &[u8]) -> Vec<u8> {
    let crit = if critical {
        tlv(0x01, &[0xff])
    } else {
        Vec::new()
    };
    seq(&[&oid(id), &crit, &tlv(tag::OCTET_STRING, value)])
}

fn end_entity_extensions(dns: &str) -> [Vec<u8>; 3] {
    [
        extension(OID_KEY_USAGE, true, &tlv(tag::BIT_STRING, &[0x07, 0x80])),
        extension(OID_EXT_KEY_USAGE, false, &seq(&[&oid(OID_SERVER_AUTH)])),
        extension(OID_SAN, false, &seq(&[&tlv(0x82, dns.as_bytes())])),
    ]
}

fn validity() -> Vec<u8> {
    seq(&[
        &tlv(tag::UTC_TIME, b"250101000000Z"),
        &tlv(tag::UTC_TIME, b"491231235959Z"),
    ])
}

fn certificate(
    serial: u8,
    issuer: &str,
    issuer_key: &Key,
    subject: &str,
    subject_key: &Key,
    dns: Option<&str>,
) -> Vec<u8> {
    let mut exts = Vec::new();
    match dns {
        None => {
            exts.push(extension(
                OID_BASIC_CONSTRAINTS,
                true,
                &seq(&[&tlv(0x01, &[0xff])]),
            ));
            exts.push(extension(
                OID_KEY_USAGE,
                true,
                &tlv(tag::BIT_STRING, &[0x02, 0x04]),
            ));
        }
        Some(d) => exts.extend(end_entity_extensions(d)),
    }
    let ext_refs: Vec<&[u8]> = exts.iter().map(Vec::as_slice).collect();
    let tbs = seq(&[
        &tlv(0xa0, &tlv(tag::INTEGER, &[2])),
        &tlv(tag::INTEGER, &[serial]),
        &issuer_key.signature_algorithm(),
        &name(issuer),
        &validity(),
        &name(subject),
        &subject_key.spki,
        &tlv(0xa3, &seq(&ext_refs)),
    ]);
    let sig = issuer_key.sign(&tbs);
    seq(&[&tbs, &issuer_key.signature_algorithm(), &bits(&sig)])
}

#[expect(
    clippy::disallowed_types,
    reason = "each generated chain takes its CA names from one counter"
)]
static CHAINS: AtomicUsize = AtomicUsize::new(0);

pub struct Chain {
    pub root: Vec<u8>,
    pub intermediate: Vec<u8>,
    pub leaf: Vec<u8>,
    pub leaf_key: Key,
}

impl Chain {
    pub fn generate(ca: KeyKind, leaf: KeyKind, dns: &str) -> Self {
        let root_key = Key::generate(ca);
        let int_key = Key::generate(ca);
        let leaf_key = Key::generate(leaf);
        let n = CHAINS.fetch_add(1, Ordering::Relaxed);
        let root_name = format!("tls-testkit root {n}");
        let int_name = format!("tls-testkit intermediate {n}");
        let root = certificate(1, &root_name, &root_key, &root_name, &root_key, None);
        let intermediate = certificate(2, &root_name, &root_key, &int_name, &int_key, None);
        let leaf = certificate(
            3,
            &int_name,
            &int_key,
            "tls-testkit leaf",
            &leaf_key,
            Some(dns),
        );
        Self {
            root,
            intermediate,
            leaf,
            leaf_key,
        }
    }
}

const OID_MTC_PROOF: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x06, 0x43];
const OID_MTC_CA_SHA256: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x01, 0x26];
const OID_TRUST_ANCHOR_ID: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x19, 0x03];
const RELATIVE_OID: u8 = 0x0d;
const CA_ID: &[u8] = &[0x81, 0xfd, 0x59, 0x02];
const LOG_1_FIRST: &[u8] = &[0x01, 0, 0, 0, 0, 0, 0];
const LOG_1_LAST: &[u8] = &[0x01, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff];

pub struct MtcChain {
    pub ca: Vec<u8>,
    pub leaf: Vec<u8>,
    pub leaf_key: Key,
    pub subtree_hash: [u8; 32],
}

fn ca_name() -> Vec<u8> {
    let atv = seq(&[&oid(OID_TRUST_ANCHOR_ID), &tlv(RELATIVE_OID, CA_ID)]);
    seq(&[&tlv(tag::SET, &atv)])
}

fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = aws_lc_rs::digest::Context::new(&aws_lc_rs::digest::SHA256);
    for p in parts {
        h.update(p);
    }
    h.finish().as_ref().try_into().expect("32 octets")
}

impl MtcChain {
    pub fn generate(leaf: KeyKind, dns: &str) -> Self {
        let ca_key = Key::generate(KeyKind::Ed25519);
        let leaf_key = Key::generate(leaf);
        let mtc_ca = seq(&[
            &ca_key.signature_algorithm(),
            &tlv(tag::INTEGER, LOG_1_FIRST),
            &tlv(tag::INTEGER, LOG_1_LAST),
        ]);
        let ca_exts = [
            extension(OID_BASIC_CONSTRAINTS, true, &seq(&[&tlv(0x01, &[0xff])])),
            extension(OID_MTC_CA_SHA256, true, &mtc_ca),
        ];
        let ca_ext_refs: Vec<&[u8]> = ca_exts.iter().map(Vec::as_slice).collect();
        let version = tlv(0xa0, &tlv(tag::INTEGER, &[2]));
        let ca_tbs = seq(&[
            &version,
            &tlv(tag::INTEGER, &[1]),
            &ca_key.signature_algorithm(),
            &ca_name(),
            &validity(),
            &ca_name(),
            &ca_key.spki,
            &tlv(0xa3, &seq(&ca_ext_refs)),
        ]);
        let ca_sig = ca_key.sign(&ca_tbs);
        let ca = seq(&[&ca_tbs, &ca_key.signature_algorithm(), &bits(&ca_sig)]);
        let (leaf, subtree_hash) = Self::end_entity(&version, &leaf_key, dns);
        Self {
            ca,
            leaf,
            leaf_key,
            subtree_hash,
        }
    }

    fn end_entity(version: &[u8], key: &Key, dns: &str) -> (Vec<u8>, [u8; 32]) {
        let exts = end_entity_extensions(dns);
        let ext_refs: Vec<&[u8]> = exts.iter().map(Vec::as_slice).collect();
        let after_spki = tlv(0xa3, &seq(&ext_refs));
        let mtc_proof = seq(&[&oid(OID_MTC_PROOF)]);
        let validity = validity();
        let subject = name("tls-testkit merkle tree leaf");
        let tbs = seq(&[
            version,
            &tlv(tag::INTEGER, LOG_1_FIRST),
            &mtc_proof,
            &ca_name(),
            &validity,
            &subject,
            &key.spki,
            &after_spki,
        ]);
        let spki_algorithm = spki_algorithm(&key.spki);
        let no_extensions = [0u8, 0];
        let tbs_cert_entry = [0u8, 1];
        let spki_hash = sha256(&[&key.spki]);
        let entry = sha256(&[
            &[0x00],
            &no_extensions,
            &tbs_cert_entry,
            version,
            &ca_name(),
            &validity,
            &subject,
            spki_algorithm,
            &[tag::OCTET_STRING, 32],
            &spki_hash,
            &after_spki,
        ]);
        let mut proof = no_extensions.to_vec();
        proof.extend([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
        proof.extend([0, 0]);
        proof.extend([0, 0, 0]);
        (seq(&[&tbs, &mtc_proof, &bits(&proof)]), entry)
    }
}

fn spki_algorithm(spki: &[u8]) -> &[u8] {
    assert_eq!(spki[0], tag::SEQUENCE, "an SPKI is a SEQUENCE");
    let header = if spki[1] < 0x80 {
        2
    } else {
        2 + usize::from(spki[1] & 0x7f)
    };
    let inner = &spki[header..];
    assert_eq!(inner[0], tag::SEQUENCE, "its algorithm is a SEQUENCE");
    assert!(inner[1] < 0x80, "an algorithm identifier is short");
    &inner[..2 + usize::from(inner[1])]
}
