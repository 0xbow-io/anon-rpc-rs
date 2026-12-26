use ml_dsa_verify::{ParameterSet, VerifyingKey};
use rsa_verify::tls::{self, Pkcs1Scheme, PssScheme};
use sha2_hmac::{sha256, sha384};
use x509_verify::der;
use x509_verify::reader::{Reader, integer};
use x509_verify::signature::{Scheme, Verifier};

use crate::Floor;

#[derive(Clone, Copy)]
enum Digest {
    Sha256,
    Sha384,
}

fn ecdsa_p256(key: &[u8], digest: Digest, message: &[u8], signature: &[u8]) -> bool {
    let (Ok(q), Ok(s)) = (
        ecc_p256::PublicKey::from_sec1(key),
        ecc_p256::ecdsa::Signature::from_der(signature),
    ) else {
        return false;
    };
    match digest {
        Digest::Sha256 => ecc_p256::vartime::verify_prehash(&q, &sha256(message), &s).is_ok(),
        Digest::Sha384 => ecc_p256::vartime::verify_prehash(&q, &sha384(message), &s).is_ok(),
    }
}

fn ecdsa_p384(key: &[u8], digest: Digest, message: &[u8], signature: &[u8]) -> bool {
    let (Ok(q), Ok(s)) = (
        ecc_p384::PublicKey::from_sec1(key),
        ecc_p384::ecdsa::Signature::from_der(signature),
    ) else {
        return false;
    };
    match digest {
        Digest::Sha256 => ecc_p384::vartime::verify_prehash(&q, &sha256(message), &s).is_ok(),
        Digest::Sha384 => ecc_p384::vartime::verify_prehash(&q, &sha384(message), &s).is_ok(),
    }
}

fn ed25519(key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let (Ok(a), Ok(s)) = (key.try_into(), signature.try_into()) else {
        return false;
    };
    ed25519::verify(a, message, s).is_ok()
}

fn rsa_key(key: &[u8]) -> Option<rsa_verify::PublicKey<'_>> {
    let s = Reader::only(key, der::SEQUENCE).ok()?;
    let mut r = Reader::new(s.contents);
    let n = integer(&mut r).ok()?;
    let e = integer(&mut r).ok()?;
    r.finish().ok()?;
    rsa_verify::PublicKey::new(n, e).ok()
}

fn rsa_pss(key: &[u8], scheme: &PssScheme, message: &[u8], signature: &[u8]) -> bool {
    match rsa_key(key) {
        Some(k) => scheme.verify(&k, message, signature).is_ok(),
        None => false,
    }
}

fn rsa_pkcs1(key: &[u8], scheme: &Pkcs1Scheme, message: &[u8], signature: &[u8]) -> bool {
    match rsa_key(key) {
        Some(k) => scheme.verify(&k, message, signature).is_ok(),
        None => false,
    }
}

fn ml_dsa(set: ParameterSet, key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    match VerifyingKey::decode(set, key) {
        Ok(k) => k.verify(message, &[], signature).is_ok(),
        Err(_) => false,
    }
}

impl<E> Verifier for Floor<E> {
    fn verify(&self, scheme: Scheme, public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let (k, m, s) = (public_key, message, signature);
        match scheme {
            Scheme::EcdsaP256Sha256 => ecdsa_p256(k, Digest::Sha256, m, s),
            Scheme::EcdsaP256Sha384 => ecdsa_p256(k, Digest::Sha384, m, s),
            Scheme::EcdsaP384Sha256 => ecdsa_p384(k, Digest::Sha256, m, s),
            Scheme::EcdsaP384Sha384 => ecdsa_p384(k, Digest::Sha384, m, s),
            Scheme::Ed25519 => ed25519(k, m, s),
            Scheme::RsaPkcs1Sha256 => rsa_pkcs1(k, &tls::RSA_PKCS1_SHA256, m, s),
            Scheme::RsaPkcs1Sha384 => rsa_pkcs1(k, &tls::RSA_PKCS1_SHA384, m, s),
            Scheme::RsaPkcs1Sha512 => rsa_pkcs1(k, &tls::RSA_PKCS1_SHA512, m, s),
            Scheme::RsaPssSha256 => rsa_pss(k, &tls::RSA_PSS_RSAE_SHA256, m, s),
            Scheme::RsaPssSha384 => rsa_pss(k, &tls::RSA_PSS_RSAE_SHA384, m, s),
            Scheme::RsaPssSha512 => rsa_pss(k, &tls::RSA_PSS_RSAE_SHA512, m, s),
            Scheme::MlDsa44 => ml_dsa(ParameterSet::MlDsa44, k, m, s),
            Scheme::MlDsa65 => ml_dsa(ParameterSet::MlDsa65, k, m, s),
            Scheme::MlDsa87 => ml_dsa(ParameterSet::MlDsa87, k, m, s),
        }
    }
}
