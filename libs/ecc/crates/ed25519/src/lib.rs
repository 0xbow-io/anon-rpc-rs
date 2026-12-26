#![no_std]
#![forbid(unsafe_code)]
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
        clippy::unwrap_used
    )
)]

use ct_choice::CtEq;
use ct_wipe::Wipe;
use ecc_25519::scalar::{self, SCALAR_BYTES, Scalar, WIDE_BYTES};
use ecc_25519::{EdwardsPoint, FIELD_BYTES};
use ecc_field::{Choice, dit, fault_point};
use sha2_hmac::Sha512;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidEncoding,
    InvalidSignature,
    SmallOrder,
    VerificationFailed,
    FaultDetected,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidEncoding => "the point's encoding doesn't decode to a curve point",
            Self::InvalidSignature => "the signature's S is not below the group order",
            Self::SmallOrder => "the public key or R has small order",
            Self::VerificationFailed => "the signature doesn't verify",
            Self::FaultDetected => "the signature failed its check before release",
        })
    }
}

impl core::error::Error for Error {}

pub const KEY_BYTES: usize = 32;

pub const SIGNATURE_BYTES: usize = 64;

const _: () = assert!(KEY_BYTES == FIELD_BYTES && SIGNATURE_BYTES == 2 * SCALAR_BYTES);

fn hash(first: &[u8], second: &[u8], message: &[u8]) -> [u8; WIDE_BYTES] {
    let mut hasher = Sha512::new();
    hasher.update(first);
    hasher.update(second);
    hasher.update(message);
    hasher.finalize()
}

fn hash_to_encoding(first: &[u8], second: &[u8], message: &[u8]) -> [u8; SCALAR_BYTES] {
    scalar::reduce_wide_bytes(&hash(first, second, message))
}

fn hash_to_scalar(first: &[u8], second: &[u8], message: &[u8]) -> Scalar {
    let mut digest = hash(first, second, message);
    let out = scalar::from_wide_bytes(&digest);
    digest.wipe();
    out
}

const fn prune(half: &[u8; SCALAR_BYTES]) -> [u8; SCALAR_BYTES] {
    let mut s = *half;
    s[0] &= 0b1111_1000;
    s[SCALAR_BYTES - 1] &= 0x7f;
    s[SCALAR_BYTES - 1] |= 0x40;
    s
}

#[derive(Clone)]
pub struct SigningKey {
    scalar: Scalar,
    prefix: [u8; SCALAR_BYTES],
    public: [u8; KEY_BYTES],
    point: EdwardsPoint,
}

impl core::fmt::Debug for SigningKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SigningKey(..)")
    }
}

impl Drop for SigningKey {
    fn drop(&mut self) {
        self.scalar.wipe();
        self.prefix.wipe();
    }
}

impl SigningKey {
    #[must_use]
    pub fn from_seed(seed: &[u8; KEY_BYTES]) -> Self {
        let _dit = dit::Guard::set();
        let mut hasher = Sha512::new();
        hasher.update(seed);
        let mut h: [u8; WIDE_BYTES] = hasher.finalize();
        let mut half = [0u8; SCALAR_BYTES];
        half.copy_from_slice(&h[..SCALAR_BYTES]);
        let mut pruned = prune(&half);
        let mut prefix = [0u8; SCALAR_BYTES];
        prefix.copy_from_slice(&h[SCALAR_BYTES..]);
        let point = EdwardsPoint::mul_base(&pruned);
        let public = point.compress();
        let scalar = scalar::from_bytes_reduced(&pruned);
        h.wipe();
        half.wipe();
        pruned.wipe();
        Self {
            scalar,
            prefix,
            public,
            point,
        }
    }

    #[must_use]
    pub const fn public_key(&self) -> &[u8; KEY_BYTES] {
        &self.public
    }

    pub fn sign(&self, message: &[u8]) -> Result<[u8; SIGNATURE_BYTES], Error> {
        let _dit = dit::Guard::set();
        let mut r = Scalar::ZERO;
        let mut out = self.sign_unchecked(message, &mut r);
        let mut again = hash_to_scalar(&self.prefix, &[], message);
        let same = again.ct_eq(&r).to_bool();
        r.wipe();
        again.wipe();
        if same && self.verifies(message, &out) {
            return Ok(out);
        }
        out.wipe();
        Err(Error::FaultDetected)
    }

    #[must_use]
    pub fn sign_unhardened(&self, message: &[u8]) -> [u8; SIGNATURE_BYTES] {
        let _dit = dit::Guard::set();
        let mut r = Scalar::ZERO;
        let out = self.sign_unchecked(message, &mut r);
        r.wipe();
        out
    }

    fn verifies(&self, message: &[u8], signature: &[u8; SIGNATURE_BYTES]) -> bool {
        let mut r_bytes = [0u8; FIELD_BYTES];
        r_bytes.copy_from_slice(&signature[..FIELD_BYTES]);
        let mut s_bytes = [0u8; SCALAR_BYTES];
        s_bytes.copy_from_slice(&signature[FIELD_BYTES..]);
        let Some(r) = EdwardsPoint::decompress(&r_bytes, true) else {
            return false;
        };
        let (_, canonical) = scalar::from_canonical_bytes(&s_bytes);
        let k = hash_to_encoding(&r_bytes, &self.public, message);
        let left = EdwardsPoint::mul_base(&s_bytes);
        let right = r.add(&self.point.mul(&k));
        s_bytes.wipe();
        canonical.and(left.ct_eq(&right)).to_bool()
    }

    fn sign_unchecked(&self, message: &[u8], r: &mut Scalar) -> [u8; SIGNATURE_BYTES] {
        *r = hash_to_scalar(&self.prefix, &[], message);
        fault_point!("ed25519.r", r);
        let mut r_bytes = scalar::to_bytes(r);
        let mut big_r = EdwardsPoint::mul_base(&r_bytes).compress();
        fault_point!("ed25519.big_r", &mut big_r);
        let mut k = hash_to_scalar(&big_r, &self.public, message);
        fault_point!("ed25519.k", &mut k);
        let mut a = self.scalar;
        fault_point!("ed25519.a", &mut a);
        let mut ka = k.mul(&a);
        fault_point!("ed25519.ka", &mut ka);
        let mut s = r.add(&ka);
        fault_point!("ed25519.s", &mut s);
        a.wipe();
        ka.wipe();
        r_bytes.wipe();
        let mut out = [0u8; SIGNATURE_BYTES];
        out[..SCALAR_BYTES].copy_from_slice(&big_r);
        out[SCALAR_BYTES..].copy_from_slice(&scalar::to_bytes(&s));
        out
    }
}

fn split(signature: &[u8; SIGNATURE_BYTES]) -> Result<([u8; FIELD_BYTES], Scalar), Error> {
    let mut r = [0u8; FIELD_BYTES];
    r.copy_from_slice(&signature[..FIELD_BYTES]);
    let mut s = [0u8; SCALAR_BYTES];
    s.copy_from_slice(&signature[FIELD_BYTES..]);
    let (s, canonical) = scalar::from_canonical_bytes(&s);
    if !canonical.to_bool() {
        return Err(Error::InvalidSignature);
    }
    Ok((r, s))
}

pub fn verify(
    public: &[u8; KEY_BYTES],
    message: &[u8],
    signature: &[u8; SIGNATURE_BYTES],
) -> Result<(), Error> {
    let (r_bytes, s) = split(signature)?;
    let a = EdwardsPoint::decompress(public, true).ok_or(Error::InvalidEncoding)?;
    let r = EdwardsPoint::decompress(&r_bytes, true).ok_or(Error::InvalidEncoding)?;
    let k = hash_to_encoding(&r_bytes, public, message);
    let sb_minus_ka = EdwardsPoint::mul_base_double_vartime(&k, &a.neg(), &scalar::to_bytes(&s));
    if sb_minus_ka.sub(&r).is_small_order().to_bool() {
        Ok(())
    } else {
        Err(Error::VerificationFailed)
    }
}

pub fn verify_strict_secret(
    public: &[u8; KEY_BYTES],
    message: &[u8],
    signature: &[u8; SIGNATURE_BYTES],
) -> Result<(), Error> {
    let a = EdwardsPoint::decompress(public, false).ok_or(Error::InvalidEncoding)?;
    if a.is_small_order().to_bool() {
        return Err(Error::SmallOrder);
    }
    let _dit = dit::Guard::set();
    let mut r_bytes = [0u8; FIELD_BYTES];
    r_bytes.copy_from_slice(&signature[..FIELD_BYTES]);
    let mut s_bytes = [0u8; SCALAR_BYTES];
    s_bytes.copy_from_slice(&signature[FIELD_BYTES..]);
    let (mut s, canonical) = scalar::from_canonical_bytes(&s_bytes);
    let mut digest = hash(&r_bytes, public, message);
    let mut k = scalar::reduce_wide_bytes(&digest);
    let mut left = EdwardsPoint::mul_base(&s_bytes);
    let mut right = a.neg().mul(&k);
    let mut recomputed = left.add(&right);
    let mut encoded = recomputed.compress();
    let accept = canonical
        .and(Choice::from_eq(encoded.ct_difference(&r_bytes), 0))
        .and(recomputed.is_small_order().complement());
    r_bytes.wipe();
    s_bytes.wipe();
    s.wipe();
    digest.wipe();
    k.wipe();
    left.wipe();
    right.wipe();
    recomputed.wipe();
    encoded.wipe();
    if accept.to_bool() {
        Ok(())
    } else {
        Err(Error::VerificationFailed)
    }
}

pub fn verify_strict(
    public: &[u8; KEY_BYTES],
    message: &[u8],
    signature: &[u8; SIGNATURE_BYTES],
) -> Result<(), Error> {
    let a = EdwardsPoint::decompress(public, false).ok_or(Error::InvalidEncoding)?;
    let (r_bytes, s) = split(signature)?;
    let k = hash_to_encoding(&r_bytes, public, message);
    let sb_minus_ka = EdwardsPoint::mul_base_double_vartime(&k, &a.neg(), &scalar::to_bytes(&s));
    let matches = sb_minus_ka.compress() == r_bytes;
    let r = if matches {
        sb_minus_ka
    } else {
        EdwardsPoint::decompress(&r_bytes, false).ok_or(Error::InvalidEncoding)?
    };
    if r.is_small_order().or(a.is_small_order()).to_bool() {
        Err(Error::SmallOrder)
    } else if matches {
        Ok(())
    } else {
        Err(Error::VerificationFailed)
    }
}
