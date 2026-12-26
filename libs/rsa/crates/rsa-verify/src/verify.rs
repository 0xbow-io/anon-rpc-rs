use core::fmt;

use crate::hash_id::{HashId, Hashes};
use crate::integer::MAX_MODULUS_OCTETS;
use crate::pkcs1::{EncodeError, emsa_pkcs1v15_matches, emsa_pkcs1v15_unprefixed_matches};
use crate::primitive::rsavp1;
use crate::pss::{Inconsistent, PssParams, emsa_pss_verify};
use crate::public_key::PublicKey;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    UnsupportedHash,
    SignatureLength,
    ModulusTooLarge,
    RepresentativeOutOfRange,
    IntegerTooLarge,
    Inconsistent(Inconsistent),
    MessageTooLong,
    ModulusTooShort,
    EncodingMismatch,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Output {
    ValidSignature,
    InvalidSignature,
    MessageTooLong,
    ModulusTooShort,
}

impl Refusal {
    #[must_use]
    pub const fn output(self) -> Output {
        match self {
            Self::MessageTooLong => Output::MessageTooLong,
            Self::ModulusTooShort => Output::ModulusTooShort,
            _ => Output::InvalidSignature,
        }
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedHash => f.write_str("hash function not provided"),
            Self::SignatureLength => f.write_str("signature is not k octets"),
            Self::ModulusTooLarge => f.write_str("RSA modulus longer than 8192 bits"),
            Self::RepresentativeOutOfRange => f.write_str("signature representative out of range"),
            Self::IntegerTooLarge => f.write_str("integer too large"),
            Self::Inconsistent(step) => write!(f, "inconsistent: {step}"),
            Self::MessageTooLong => f.write_str("message too long"),
            Self::ModulusTooShort => f.write_str("RSA modulus too short"),
            Self::EncodingMismatch => f.write_str("encoded messages differ"),
        }
    }
}

impl core::error::Error for Refusal {}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `verify_pss_spec` proves every index in range"
)]
pub fn verify_pss<H: Hashes>(
    hashes: &H,
    params: &PssParams,
    key: &PublicKey<'_>,
    message: &[u8],
    signature: &[u8],
) -> Result<(), Refusal> {
    if !hashes.supports(params.hash) || !hashes.supports(params.mgf_hash) {
        return Err(Refusal::UnsupportedHash);
    }
    let mut buffer = [0u8; MAX_MODULUS_OCTETS];
    let m = representative(key, signature, &mut buffer)?;
    let em_bits = key.modulus_bits() - 1;
    let em_len = em_bits.div_ceil(8);
    let skipped = m.len() - em_len;
    assert!(skipped <= 1, "emLen is k - 1 or k");
    if skipped == 1 && m[0] != 0 {
        return Err(Refusal::IntegerTooLarge);
    }
    emsa_pss_verify(hashes, params, message, &m[skipped..], em_bits).map_err(Refusal::Inconsistent)
}

pub fn verify_pkcs1v15<H: Hashes>(
    hashes: &H,
    hash: HashId,
    key: &PublicKey<'_>,
    message: &[u8],
    signature: &[u8],
) -> Result<(), Refusal> {
    if !hashes.supports(hash) {
        return Err(Refusal::UnsupportedHash);
    }
    let mut buffer = [0u8; MAX_MODULUS_OCTETS];
    let em = representative(key, signature, &mut buffer)?;
    match emsa_pkcs1v15_matches(hashes, hash, message, em) {
        Ok(true) => Ok(()),
        Ok(false) => Err(Refusal::EncodingMismatch),
        Err(EncodeError::MessageTooLong) => Err(Refusal::MessageTooLong),
        Err(EncodeError::EmLenTooShort) => Err(Refusal::ModulusTooShort),
    }
}

pub fn verify_pkcs1v15_unprefixed(
    key: &PublicKey<'_>,
    data: &[u8],
    signature: &[u8],
) -> Result<(), Refusal> {
    let mut buffer = [0u8; MAX_MODULUS_OCTETS];
    let em = representative(key, signature, &mut buffer)?;
    match emsa_pkcs1v15_unprefixed_matches(data, em) {
        Ok(true) => Ok(()),
        Ok(false) => Err(Refusal::EncodingMismatch),
        Err(EncodeError::MessageTooLong) => Err(Refusal::MessageTooLong),
        Err(EncodeError::EmLenTooShort) => Err(Refusal::ModulusTooShort),
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `representative_spec` proves every index in range"
)]
fn representative<'b>(
    key: &PublicKey<'_>,
    signature: &[u8],
    buffer: &'b mut [u8; MAX_MODULUS_OCTETS],
) -> Result<&'b [u8], Refusal> {
    let k = key.modulus_len();
    if signature.len() != k {
        return Err(Refusal::SignatureLength);
    }
    if k > MAX_MODULUS_OCTETS {
        return Err(Refusal::ModulusTooLarge);
    }
    let m = &mut buffer[..k];
    rsavp1(key, signature, m).map_err(|_| Refusal::RepresentativeOutOfRange)?;
    Ok(m)
}
