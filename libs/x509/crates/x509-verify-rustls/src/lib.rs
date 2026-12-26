#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]
#![forbid(unsafe_code)]

use rustls_pki_types::SignatureVerificationAlgorithm;
use webpki::aws_lc_rs as algs;
use x509_verify::signature::{Scheme, Verifier};

fn algorithm(scheme: Scheme) -> &'static dyn SignatureVerificationAlgorithm {
    match scheme {
        Scheme::EcdsaP256Sha256 => algs::ECDSA_P256_SHA256,
        Scheme::EcdsaP256Sha384 => algs::ECDSA_P256_SHA384,
        Scheme::EcdsaP384Sha256 => algs::ECDSA_P384_SHA256,
        Scheme::EcdsaP384Sha384 => algs::ECDSA_P384_SHA384,
        Scheme::Ed25519 => algs::ED25519,
        Scheme::RsaPkcs1Sha256 => algs::RSA_PKCS1_2048_8192_SHA256,
        Scheme::RsaPkcs1Sha384 => algs::RSA_PKCS1_2048_8192_SHA384,
        Scheme::RsaPkcs1Sha512 => algs::RSA_PKCS1_2048_8192_SHA512,
        Scheme::RsaPssSha256 => algs::RSA_PSS_2048_8192_SHA256_LEGACY_KEY,
        Scheme::RsaPssSha384 => algs::RSA_PSS_2048_8192_SHA384_LEGACY_KEY,
        Scheme::RsaPssSha512 => algs::RSA_PSS_2048_8192_SHA512_LEGACY_KEY,
        Scheme::MlDsa44 => algs::ML_DSA_44,
        Scheme::MlDsa65 => algs::ML_DSA_65,
        Scheme::MlDsa87 => algs::ML_DSA_87,
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct AwsLcRs;

impl Verifier for AwsLcRs {
    fn verify(&self, scheme: Scheme, public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
        algorithm(scheme)
            .verify_signature(public_key, message, signature)
            .is_ok()
    }
}
