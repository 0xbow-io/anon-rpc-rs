use ct_wipe::Wipe;
use ecc_ecdsa::{MAX_CANDIDATES, Nonces};
use ecc_field::{Choice, dit, fault_point};

use crate::Error;
use crate::field::{FIELD_BYTES, LIMBS, Scalar, order, reduce_once, scalar_reduced};
use crate::keys::{PublicKey, SecretKey};
use crate::mul::{mul_base, mul_variable};
use crate::point::ProjectivePoint;
use crate::sec1::Point;

pub const SIGNATURE_BYTES: usize = 2 * FIELD_BYTES;

#[derive(Clone, Copy, Debug)]
pub struct Signature {
    r: Scalar,
    s: Scalar,
}

impl Signature {
    pub fn from_scalars(r: &Scalar, s: &Scalar) -> Result<Self, Error> {
        if r.is_zero().or(s.is_zero()).to_bool() {
            return Err(Error::InvalidSignature);
        }
        Ok(Self { r: *r, s: *s })
    }

    pub fn from_bytes(bytes: &[u8; SIGNATURE_BYTES]) -> Result<Self, Error> {
        let (r, s) = bytes.split_at(FIELD_BYTES);
        let r: &[u8; FIELD_BYTES] = r.try_into().map_err(|_| Error::InvalidSignature)?;
        let s: &[u8; FIELD_BYTES] = s.try_into().map_err(|_| Error::InvalidSignature)?;
        Self::from_be_bytes(r, s)
    }

    pub fn from_be_bytes(r: &[u8; FIELD_BYTES], s: &[u8; FIELD_BYTES]) -> Result<Self, Error> {
        let (r, r_below) = Scalar::from_be_bytes(r);
        let (s, s_below) = Scalar::from_be_bytes(s);
        if !r_below.and(s_below).to_bool() {
            return Err(Error::InvalidSignature);
        }
        Self::from_scalars(&r, &s)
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
    reason = "Lean: `digest_scalar_spec` proves every index in range"
)]
pub(crate) fn digest_scalar(digest: &[u8]) -> Scalar {
    let used = if digest.len() < FIELD_BYTES {
        digest.len()
    } else {
        FIELD_BYTES
    };
    let mut e = [0u8; FIELD_BYTES];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `used`, at most `FIELD_BYTES`.
    while i < used {
        e[FIELD_BYTES - used + i] = digest[i];
        i += 1;
    }
    scalar_reduced(&e)
}

fn sign_with(secret: &Scalar, nonce: &Scalar, hash: &Scalar) -> Option<Signature> {
    let (x_r, _, identity) = mul_base(nonce).to_affine_coordinates();
    assert!(!identity.to_bool(), "kG is not the identity");
    let mut x_value = x_r.to_canonical();
    fault_point!("ecdsa.x_r", &mut x_value);
    let (mut r, below) = Scalar::from_canonical(&reduce_once(&x_value, order()));
    assert!(below.to_bool(), "x_R mod n is below n");
    fault_point!("ecdsa.r", &mut r);
    let mut d = *secret;
    fault_point!("ecdsa.d", &mut d);
    let mut rd = r.mul(&d);
    fault_point!("ecdsa.rd", &mut rd);
    let mut sum = hash.add(&rd);
    fault_point!("ecdsa.sum", &mut sum);
    let mut k_inv = nonce.invert();
    fault_point!("ecdsa.k_inv", &mut k_inv);
    let mut s = k_inv.mul(&sum);
    fault_point!("ecdsa.s", &mut s);
    d.wipe();
    rd.wipe();
    sum.wipe();
    k_inv.wipe();
    if r.is_zero().or(s.is_zero()).to_bool() {
        return None;
    }
    Some(Signature { r, s })
}

fn differs(scalar: &Scalar, value: &[u64; LIMBS]) -> Choice {
    let (other, below) = Scalar::from_canonical(value);
    scalar.ct_eq(&other).and(below).complement()
}

fn nonces(key: &SecretKey, e: &Scalar) -> Nonces {
    let mut x = [0u8; FIELD_BYTES];
    key.scalar().write_be_bytes(&mut x);
    let mut h1 = [0u8; FIELD_BYTES];
    e.write_be_bytes(&mut h1);
    let nonces = Nonces::new(&x, &h1);
    x.wipe();
    nonces
}

fn candidate(nonces: &mut Nonces, index: usize) -> (Scalar, bool) {
    if index > 0 {
        nonces.reject();
    }
    let (k, below) = Scalar::from_be_bytes(&nonces.candidate());
    (k, below.and(k.is_zero().complement()).to_bool())
}

fn sign_unchecked(key: &SecretKey, digest: &[u8]) -> Result<(Signature, usize, Scalar), Error> {
    let mut e = digest_scalar(digest);
    fault_point!("ecdsa.e", &mut e);
    let mut nonces = nonces(key, &e);
    let mut index = 0;
    while index < MAX_CANDIDATES {
        let (mut k, valid) = candidate(&mut nonces, index);
        index += 1;
        if !valid {
            continue;
        }
        fault_point!("ecdsa.k", &mut k);
        if let Some(signature) = sign_with(key.scalar(), &k, &e) {
            return Ok((signature, index - 1, k));
        }
    }
    Err(Error::NonceExhausted)
}

fn check(
    key: &SecretKey,
    digest: &[u8],
    signature: &mut Signature,
    index: usize,
    nonce: &mut Scalar,
) -> Result<(), Error> {
    let mut again = nonces(key, &digest_scalar(digest));
    let mut k = Scalar::ZERO;
    let mut drawn = 0;
    while drawn <= index && drawn < MAX_CANDIDATES {
        k = candidate(&mut again, drawn).0;
        drawn += 1;
    }
    let same = k.ct_eq(nonce).to_bool();
    k.wipe();
    nonce.wipe();
    if same && verify_prehash(&key.public_key(), digest, signature).is_ok() {
        return Ok(());
    }
    signature.r.wipe();
    signature.s.wipe();
    Err(Error::FaultDetected)
}

pub fn sign_prehash(key: &SecretKey, digest: &[u8]) -> Result<Signature, Error> {
    let _dit = dit::Guard::set();
    let (mut signature, index, mut nonce) = sign_unchecked(key, digest)?;
    check(key, digest, &mut signature, index, &mut nonce)?;
    Ok(signature)
}

pub fn sign_prehash_unhardened(key: &SecretKey, digest: &[u8]) -> Result<Signature, Error> {
    let _dit = dit::Guard::set();
    let (signature, _, _) = sign_unchecked(key, digest)?;
    Ok(signature)
}

fn double_mul(u1: &Scalar, u2: &Scalar, q: &ProjectivePoint) -> ProjectivePoint {
    mul_base(u1).add(&mul_variable(q, u2))
}

pub fn verify_prehash(key: &PublicKey, digest: &[u8], signature: &Signature) -> Result<(), Error> {
    let s_inv = signature.s.invert();
    let u1 = digest_scalar(digest).mul(&s_inv);
    let u2 = signature.r.mul(&s_inv);
    match double_mul(&u1, &u2, &key.point().projective()).to_point() {
        Point::Identity => Err(Error::VerificationFailed),
        Point::Affine(point) => {
            let x_mod_n = reduce_once(&point.x().to_canonical(), order());
            if differs(&signature.r, &x_mod_n).to_bool() {
                Err(Error::VerificationFailed)
            } else {
                Ok(())
            }
        }
    }
}
