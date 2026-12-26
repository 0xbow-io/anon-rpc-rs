use crate::Error;
use crate::ecdh::PublicKey;
use crate::field::{FIELD_BYTES, LIMBS, Scalar, order};
use crate::mul::{mul_base, mul_variable};

pub const SIGNATURE_BYTES: usize = 2 * FIELD_BYTES;

#[derive(Clone, Copy, Debug)]
pub struct Signature {
    r: Scalar,
    s: Scalar,
}

impl Signature {
    pub fn from_bytes(bytes: &[u8; SIGNATURE_BYTES]) -> Result<Self, Error> {
        let (r, s) = bytes.split_at(FIELD_BYTES);
        let r: &[u8; FIELD_BYTES] = r.try_into().map_err(|_| Error::InvalidSignature)?;
        let s: &[u8; FIELD_BYTES] = s.try_into().map_err(|_| Error::InvalidSignature)?;
        Self::from_be_bytes(r, s)
    }

    pub fn from_be_bytes(r: &[u8; FIELD_BYTES], s: &[u8; FIELD_BYTES]) -> Result<Self, Error> {
        let (r, r_below) = Scalar::from_be_bytes(r);
        let (s, s_below) = Scalar::from_be_bytes(s);
        let nonzero = r.is_zero().or(s.is_zero()).complement();
        if r_below.and(s_below).and(nonzero).to_bool() {
            Ok(Self { r, s })
        } else {
            Err(Error::InvalidSignature)
        }
    }

    pub fn from_der(der: &[u8]) -> Result<Self, Error> {
        let (r, s) = ecc_ecdsa::der::decode_signature::<FIELD_BYTES>(der)
            .map_err(|_| Error::InvalidSignature)?;
        Self::from_be_bytes(&r, &s)
    }

    #[must_use]
    pub fn to_bytes(&self) -> [u8; SIGNATURE_BYTES] {
        let mut out = [0u8; SIGNATURE_BYTES];
        let (r, s) = out.split_at_mut(FIELD_BYTES);
        self.r.write_be_bytes(r);
        self.s.write_be_bytes(s);
        out
    }

    #[must_use]
    pub const fn r(&self) -> &Scalar {
        &self.r
    }

    #[must_use]
    pub const fn s(&self) -> &Scalar {
        &self.s
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `minus_order_spec` proves every index in range"
)]
const fn minus_order(value: &[u64; LIMBS]) -> [u64; LIMBS] {
    let n = order();
    let mut out = [0u64; LIMBS];
    let mut borrow = 0u64;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        let (d, b1) = value[i].overflowing_sub(n[i]);
        let (d, b2) = d.overflowing_sub(borrow);
        out[i] = d;
        borrow = (b1 | b2) as u64;
        i += 1;
    }
    assert!(borrow == 0, "the value is at least n");
    out
}

fn reduced(value: &[u64; LIMBS]) -> Scalar {
    let (scalar, below) = Scalar::from_canonical(value);
    if below.to_bool() {
        return scalar;
    }
    let (scalar, below) = Scalar::from_canonical(&minus_order(value));
    assert!(below.to_bool(), "a 384-bit value minus n is below n");
    scalar
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `digest_scalar_spec` proves every index in range"
)]
pub(crate) fn digest_scalar(digest: &[u8]) -> Scalar {
    let used = if digest.len() < FIELD_BYTES {
        digest.len()
    } else {
        FIELD_BYTES
    };
    let mut e = [0u64; LIMBS];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `used`, at most `FIELD_BYTES`.
    while i < used {
        let position = used - 1 - i;
        e[position / 8] |= u64::from(digest[i]) << (8 * (position % 8));
        i += 1;
    }
    reduced(&e)
}

pub fn verify_prehash(key: &PublicKey, digest: &[u8], signature: &Signature) -> Result<(), Error> {
    let s_inv = signature.s.invert();
    let u1 = digest_scalar(digest).mul(&s_inv);
    let u2 = signature.r.mul(&s_inv);
    let sum = mul_base(&u1).add(&mul_variable(&key.point().projective(), &u2));
    let (x, _, identity) = sum.to_affine();
    if identity.to_bool() {
        return Err(Error::VerificationFailed);
    }
    if reduced(&x.to_canonical()).ct_eq(&signature.r).to_bool() {
        Ok(())
    } else {
        Err(Error::VerificationFailed)
    }
}
