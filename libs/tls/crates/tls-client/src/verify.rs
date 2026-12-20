#[cfg(target_has_atomic = "ptr")]
use alloc::sync::Arc;

use x509_verify::DateTime;
use x509_verify::cert::Certificate;
use x509_verify::path::{ReferenceId, TrustAnchor, verify_server};
use x509_verify::scan::{Step, each};
use x509_verify::signature::{Curve, MlDsaSet, PublicKey, Scheme, Verifier};

use crate::client::ServerName;
use crate::error::{AlertDescription, Error, Reason};
use crate::messages::{Chain, MAX_CERTIFICATES};
use crate::provider::Provider;
use crate::suite::MAX_HASH_LEN;

pub mod scheme {
    pub const RSA_PKCS1_SHA256: u16 = 0x0401;
    pub const RSA_PKCS1_SHA384: u16 = 0x0501;
    pub const RSA_PKCS1_SHA512: u16 = 0x0601;
    pub const ECDSA_SECP256R1_SHA256: u16 = 0x0403;
    pub const ECDSA_SECP384R1_SHA384: u16 = 0x0503;
    pub const RSA_PSS_RSAE_SHA256: u16 = 0x0804;
    pub const RSA_PSS_RSAE_SHA384: u16 = 0x0805;
    pub const RSA_PSS_RSAE_SHA512: u16 = 0x0806;
    pub const ED25519: u16 = 0x0807;
    pub const MLDSA44: u16 = 0x0904;
    pub const MLDSA65: u16 = 0x0905;
    pub const MLDSA87: u16 = 0x0906;
}

pub const OFFERED_SCHEMES: [u16; 12] = [
    scheme::MLDSA65,
    scheme::MLDSA87,
    scheme::MLDSA44,
    scheme::ECDSA_SECP256R1_SHA256,
    scheme::ECDSA_SECP384R1_SHA384,
    scheme::ED25519,
    scheme::RSA_PSS_RSAE_SHA256,
    scheme::RSA_PSS_RSAE_SHA384,
    scheme::RSA_PSS_RSAE_SHA512,
    scheme::RSA_PKCS1_SHA256,
    scheme::RSA_PKCS1_SHA384,
    scheme::RSA_PKCS1_SHA512,
];

pub trait ServerVerifier {
    fn verify_chain<V: Verifier + ?Sized>(
        &self,
        verifier: &V,
        end_entity: &[u8],
        intermediates: &[&[u8]],
        server: ReferenceId<'_>,
        now: DateTime,
    ) -> Result<(), x509_verify::Error>;
}

impl<T: ServerVerifier> ServerVerifier for &T {
    fn verify_chain<V: Verifier + ?Sized>(
        &self,
        verifier: &V,
        end_entity: &[u8],
        intermediates: &[&[u8]],
        server: ReferenceId<'_>,
        now: DateTime,
    ) -> Result<(), x509_verify::Error> {
        (**self).verify_chain(verifier, end_entity, intermediates, server, now)
    }
}

#[cfg(target_has_atomic = "ptr")]
impl<T: ServerVerifier> ServerVerifier for Arc<T> {
    fn verify_chain<V: Verifier + ?Sized>(
        &self,
        verifier: &V,
        end_entity: &[u8],
        intermediates: &[&[u8]],
        server: ReferenceId<'_>,
        now: DateTime,
    ) -> Result<(), x509_verify::Error> {
        (**self).verify_chain(verifier, end_entity, intermediates, server, now)
    }
}

pub trait Authenticator<P: Provider> {
    fn authenticate<'k>(
        &self,
        p: &P,
        chain: &Chain<'k>,
        server: ServerName<'_>,
        now: DateTime,
    ) -> Result<PublicKey<'k>, Error>;
}

struct Copied<'s, 'k>(&'s Chain<'k>);

impl<'k> Step<[&'k [u8]; MAX_CERTIFICATES]> for Copied<'_, 'k> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `presented_spec` proves every index in range"
    )]
    fn at(
        &self,
        i: usize,
        certs: &mut [&'k [u8]; MAX_CERTIFICATES],
    ) -> Result<(), x509_verify::Error> {
        certs[i] = self.0.cert(i);
        Ok(())
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `presented_spec` proves every index in range"
)]
fn verify_presented<T: ServerVerifier, P: Provider>(
    trust: &T,
    p: &P,
    chain: &Chain<'_>,
    server: ServerName<'_>,
    now: DateTime,
) -> Result<(), x509_verify::Error> {
    let mut certs: [&[u8]; MAX_CERTIFICATES] = [&[]; MAX_CERTIFICATES];
    each(&Copied(chain), 0, chain.len(), &mut certs)?;
    trust.verify_chain(p, certs[0], &certs[1..chain.len()], server.reference(), now)
}

impl<P: Provider, T: ServerVerifier> Authenticator<P> for T {
    fn authenticate<'k>(
        &self,
        p: &P,
        chain: &Chain<'k>,
        server: ServerName<'_>,
        now: DateTime,
    ) -> Result<PublicKey<'k>, Error> {
        verify_presented(self, p, chain, server, now)
            .map_err(|e| Error::Certificate(chain_alert(e), e))?;
        let cert = Certificate::decode(chain.cert(0))
            .map_err(|e| Error::Certificate(AlertDescription::BadCertificate, e))?;
        PublicKey::decode(&cert.tbs.spki).map_err(|e| Error::Certificate(chain_alert(e), e))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct WebPkiVerifier<'a> {
    pub anchors: &'a [TrustAnchor<'a>],
}

impl ServerVerifier for WebPkiVerifier<'_> {
    fn verify_chain<V: Verifier + ?Sized>(
        &self,
        verifier: &V,
        end_entity: &[u8],
        intermediates: &[&[u8]],
        server: ReferenceId<'_>,
        now: DateTime,
    ) -> Result<(), x509_verify::Error> {
        verify_server(
            verifier,
            self.anchors,
            end_entity,
            intermediates,
            now,
            server,
        )
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Either<A, B> {
    pub first: A,
    pub second: B,
}

impl<A: ServerVerifier, B: ServerVerifier> ServerVerifier for Either<A, B> {
    fn verify_chain<V: Verifier + ?Sized>(
        &self,
        verifier: &V,
        end_entity: &[u8],
        intermediates: &[&[u8]],
        server: ReferenceId<'_>,
        now: DateTime,
    ) -> Result<(), x509_verify::Error> {
        match self
            .first
            .verify_chain(verifier, end_entity, intermediates, server, now)
        {
            Ok(()) => Ok(()),
            Err(_) => self
                .second
                .verify_chain(verifier, end_entity, intermediates, server, now),
        }
    }
}

pub fn chain_alert(e: x509_verify::Error) -> AlertDescription {
    use x509_verify::Error as X;
    match e {
        X::UnknownIssuer => AlertDescription::UnknownCa,
        X::Expired | X::NotYetValid => AlertDescription::CertificateExpired,
        X::UnsupportedAlgorithm => AlertDescription::UnsupportedCertificate,
        _ => AlertDescription::BadCertificate,
    }
}

pub fn certificate_verify_scheme(code: u16, key: &PublicKey<'_>) -> Option<Scheme> {
    use rsa_verify::x509::KeyAlgorithm;
    match (code, *key) {
        (scheme::ECDSA_SECP256R1_SHA256, PublicKey::Ec(Curve::P256, _)) => {
            Some(Scheme::EcdsaP256Sha256)
        }
        (scheme::ECDSA_SECP384R1_SHA384, PublicKey::Ec(Curve::P384, _)) => {
            Some(Scheme::EcdsaP384Sha384)
        }
        (scheme::ED25519, PublicKey::Ed25519(_)) => Some(Scheme::Ed25519),
        (scheme::RSA_PSS_RSAE_SHA256, PublicKey::Rsa(KeyAlgorithm::RsaEncryption, _)) => {
            Some(Scheme::RsaPssSha256)
        }
        (scheme::RSA_PSS_RSAE_SHA384, PublicKey::Rsa(KeyAlgorithm::RsaEncryption, _)) => {
            Some(Scheme::RsaPssSha384)
        }
        (scheme::RSA_PSS_RSAE_SHA512, PublicKey::Rsa(KeyAlgorithm::RsaEncryption, _)) => {
            Some(Scheme::RsaPssSha512)
        }
        (scheme::MLDSA44, PublicKey::MlDsa(MlDsaSet::MlDsa44, _)) => Some(Scheme::MlDsa44),
        (scheme::MLDSA65, PublicKey::MlDsa(MlDsaSet::MlDsa65, _)) => Some(Scheme::MlDsa65),
        (scheme::MLDSA87, PublicKey::MlDsa(MlDsaSet::MlDsa87, _)) => Some(Scheme::MlDsa87),
        _ => None,
    }
}

const CONTENT_PREFIX_LEN: usize = 64;
const SERVER_CONTEXT: &[u8] = b"TLS 1.3, server CertificateVerify";
const MAX_CONTENT: usize = CONTENT_PREFIX_LEN + SERVER_CONTEXT.len() + 1 + MAX_HASH_LEN;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `content_spec` proves every index in range"
)]
pub fn certificate_verify_content(transcript_hash: &[u8], out: &mut [u8; MAX_CONTENT]) -> usize {
    assert!(transcript_hash.len() <= MAX_HASH_LEN, "one hash");
    out[..CONTENT_PREFIX_LEN].fill(0x20);
    let mut at = CONTENT_PREFIX_LEN;
    out[at..at + SERVER_CONTEXT.len()].copy_from_slice(SERVER_CONTEXT);
    at += SERVER_CONTEXT.len();
    out[at] = 0;
    at += 1;
    out[at..at + transcript_hash.len()].copy_from_slice(transcript_hash);
    at + transcript_hash.len()
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `check_certificate_verify_spec` proves every index in range"
)]
pub fn check_certificate_verify<V: Verifier + ?Sized>(
    verifier: &V,
    offered: &[u16],
    key: &PublicKey<'_>,
    code: u16,
    signature: &[u8],
    transcript_hash: &[u8],
) -> Result<(), Error> {
    if !offered.contains(&code) {
        return Err(Error::illegal(Reason::SignatureScheme));
    }
    let Some(scheme) = certificate_verify_scheme(code, key) else {
        return Err(Error::illegal(Reason::SignatureScheme));
    };
    let mut content = [0u8; MAX_CONTENT];
    let n = certificate_verify_content(transcript_hash, &mut content);
    if verifier.verify(scheme, key.octets(), &content[..n], signature) {
        Ok(())
    } else {
        Err(Error::Local(
            AlertDescription::DecryptError,
            Reason::Signature,
        ))
    }
}
