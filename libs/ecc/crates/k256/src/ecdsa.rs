use ct_wipe::Wipe;
use ecc_ecdsa::{MAX_CANDIDATES, Nonces};
use ecc_field::{Choice, dit, fault_point};

use crate::Error;
use crate::field::{FIELD_BYTES, LIMBS, Scalar, is_high, limbs_of, order, reduce_once};
use crate::keys::{PublicKey, SecretKey};
use crate::mul::{double_mul_vartime, mul_base, mul_variable};
use crate::point::ProjectivePoint;
use crate::sec1::{AffinePoint, Point, decompress};

pub const SIGNATURE_BYTES: usize = 2 * FIELD_BYTES;

#[derive(Clone, Copy, Debug)]
pub struct Signature {
    r: Scalar,
    s: Scalar,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecoveryId {
    y_odd: bool,
    x_reduced: bool,
}

impl RecoveryId {
    #[must_use]
    pub const fn new(y_odd: bool, x_reduced: bool) -> Self {
        Self { y_odd, x_reduced }
    }

    #[must_use]
    pub const fn from_byte(byte: u8) -> Option<Self> {
        if byte > 3 {
            return None;
        }
        Some(Self::new(byte & 1 == 1, byte & 2 == 2))
    }

    #[must_use]
    pub const fn to_byte(self) -> u8 {
        (self.y_odd as u8) | ((self.x_reduced as u8) << 1)
    }

    #[must_use]
    pub const fn is_y_odd(self) -> bool {
        self.y_odd
    }

    #[must_use]
    pub const fn is_x_reduced(self) -> bool {
        self.x_reduced
    }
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

    #[must_use]
    pub fn is_low_s(&self) -> bool {
        !is_high(&self.s.to_canonical()).to_bool()
    }

    #[must_use]
    pub fn normalize_s(&self) -> Self {
        let high = is_high(&self.s.to_canonical());
        Self {
            r: self.r,
            s: Scalar::select(&self.s, &self.s.neg(), high),
        }
    }
}

fn digest_scalar(digest: &[u8; FIELD_BYTES]) -> Scalar {
    crate::keys::reduce_scalar(digest)
}

fn sign_with(secret: &Scalar, nonce: &Scalar, hash: &Scalar) -> Option<(Signature, RecoveryId)> {
    let (x_r, y_r, identity) = mul_base(nonce).to_affine_coordinates();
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
    let mut y_value = y_r.to_canonical();
    fault_point!("ecdsa.y_r", &mut y_value);
    let recovery = RecoveryId::new(y_value[0] & 1 == 1, differs(&r, &x_value).to_bool());
    Some((Signature { r, s }, recovery))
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

fn sign_unchecked(
    key: &SecretKey,
    digest: &[u8; FIELD_BYTES],
) -> Result<(Signature, RecoveryId, usize, Scalar), Error> {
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
        if let Some((signature, recovery)) = sign_with(key.scalar(), &k, &e) {
            return Ok((signature, recovery, index - 1, k));
        }
    }
    Err(Error::NonceExhausted)
}

fn check(
    key: &SecretKey,
    digest: &[u8; FIELD_BYTES],
    signature: &mut Signature,
    recovery: RecoveryId,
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
    if same && verifies_with_recovery(&key.public_key(), digest, signature, recovery) {
        return Ok(());
    }
    signature.r.wipe();
    signature.s.wipe();
    Err(Error::FaultDetected)
}

fn verifies_with_recovery(
    key: &PublicKey,
    digest: &[u8; FIELD_BYTES],
    signature: &Signature,
    recovery: RecoveryId,
) -> bool {
    let s_inv = signature.s.invert();
    let u1 = digest_scalar(digest).mul(&s_inv);
    let u2 = signature.r.mul(&s_inv);
    let r1 = mul_base(&u1).add(&mul_variable(&key.point().projective(), &u2));
    let (x, y, identity) = r1.to_affine_coordinates();
    let x_value = x.to_canonical();
    let x_mod_n = reduce_once(&x_value, order());
    let named = RecoveryId::new(
        y.is_odd().to_bool(),
        differs(&signature.r, &x_value).to_bool(),
    );
    let equal = identity
        .complement()
        .and(differs(&signature.r, &x_mod_n).complement())
        .to_bool();
    equal && named == recovery
}

pub fn sign_prehash_unnormalized(
    key: &SecretKey,
    digest: &[u8; FIELD_BYTES],
) -> Result<(Signature, RecoveryId), Error> {
    let _dit = dit::Guard::set();
    let (mut signature, recovery, index, mut nonce) = sign_unchecked(key, digest)?;
    check(key, digest, &mut signature, recovery, index, &mut nonce)?;
    Ok((signature, recovery))
}

pub fn sign_prehash(
    key: &SecretKey,
    digest: &[u8; FIELD_BYTES],
) -> Result<(Signature, RecoveryId), Error> {
    let _dit = dit::Guard::set();
    let (signature, recovery, index, mut nonce) = sign_unchecked(key, digest)?;
    let (mut signature, recovery) = low_s(&signature, recovery);
    check(key, digest, &mut signature, recovery, index, &mut nonce)?;
    Ok((signature, recovery))
}

pub fn sign_prehash_unhardened(
    key: &SecretKey,
    digest: &[u8; FIELD_BYTES],
) -> Result<(Signature, RecoveryId), Error> {
    let _dit = dit::Guard::set();
    let (signature, recovery, _, _) = sign_unchecked(key, digest)?;
    Ok(low_s(&signature, recovery))
}

fn low_s(signature: &Signature, recovery: RecoveryId) -> (Signature, RecoveryId) {
    let high = !signature.is_low_s();
    (
        signature.normalize_s(),
        RecoveryId::new(recovery.y_odd ^ high, recovery.x_reduced),
    )
}

fn double_mul(u1: &Scalar, u2: &Scalar, q: &ProjectivePoint) -> ProjectivePoint {
    double_mul_vartime(u1, u2, q)
}

pub fn verify_prehash(
    key: &PublicKey,
    digest: &[u8; FIELD_BYTES],
    signature: &Signature,
) -> Result<(), Error> {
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

pub fn verify_prehash_low_s(
    key: &PublicKey,
    digest: &[u8; FIELD_BYTES],
    signature: &Signature,
) -> Result<(), Error> {
    if !signature.is_low_s() {
        return Err(Error::InvalidSignature);
    }
    verify_prehash(key, digest, signature)
}

pub fn recover_prehash(
    digest: &[u8; FIELD_BYTES],
    signature: &Signature,
    recovery: RecoveryId,
) -> Result<PublicKey, Error> {
    let (u1, u2, r_point) = recovery_terms(digest, signature, recovery)?;
    recovered_key(&double_mul(&u1, &u2, &r_point.projective()))
}

pub fn recover_prehash_secret(
    digest: &[u8; FIELD_BYTES],
    signature: &Signature,
    recovery: RecoveryId,
) -> Result<PublicKey, Error> {
    let _dit = dit::Guard::set();
    let (mut u1, mut u2, r_point) = recovery_terms(digest, signature, recovery)?;
    let q = mul_base(&u1).add(&mul_variable(&r_point.projective(), &u2));
    u1.wipe();
    u2.wipe();
    recovered_key(&q)
}

fn recovery_terms(
    digest: &[u8; FIELD_BYTES],
    signature: &Signature,
    recovery: RecoveryId,
) -> Result<(Scalar, Scalar, AffinePoint), Error> {
    let mut x_r = [0u8; FIELD_BYTES];
    signature.r.write_be_bytes(&mut x_r);
    if recovery.x_reduced {
        x_r = add_order(&x_r).ok_or(Error::RecoveryFailed)?;
    }
    let r_point = decompress(&x_r, recovery.y_odd).map_err(|_| Error::RecoveryFailed)?;
    let r_inv = signature.r.invert();
    let u1 = r_inv.mul(&digest_scalar(digest)).neg();
    let u2 = r_inv.mul(&signature.s);
    Ok((u1, u2, r_point))
}

fn recovered_key(q: &ProjectivePoint) -> Result<PublicKey, Error> {
    match q.to_point() {
        Point::Identity => Err(Error::RecoveryFailed),
        Point::Affine(point) => Ok(PublicKey::from_affine(point)),
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `add_order_spec` proves every index in range"
)]
fn add_order(x: &[u8; FIELD_BYTES]) -> Option<[u8; FIELD_BYTES]> {
    let value = limbs_of(x);
    let n = order();
    let mut sum = [0u64; LIMBS];
    let mut carry = 0u64;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        let (partial, c1) = value[i].overflowing_add(n[i]);
        let (partial, c2) = partial.overflowing_add(carry);
        sum[i] = partial;
        carry = u64::from(c1 | c2);
        i += 1;
    }
    if carry != 0 {
        return None;
    }
    let mut out = [0u8; FIELD_BYTES];
    let mut j = 0;
    // Bound: `j` rises by one each pass and stops at `FIELD_BYTES`.
    while j < FIELD_BYTES {
        out[j] = (sum[LIMBS - 1 - j / 8] >> (8 * (7 - j % 8))).to_le_bytes()[0];
        j += 1;
    }
    Some(out)
}
