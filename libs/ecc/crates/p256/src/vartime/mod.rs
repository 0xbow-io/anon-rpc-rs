//! P-256 arithmetic for signature verification, where the key, the digest and the signature are
//! all public, so the code may branch and index on them (the owner's ruling of 2026-12-20).
//!
//! The base field keeps the crate's Montgomery form (R = 2^256) but reduces with P-256's own
//! word shape; points are Jacobian with a = -3; `u1 G + u2 Q` interleaves two width-w NAFs over
//! one chain of doublings, `G`'s odd multiples coming from a table built at compile time. Nothing
//! here touches a secret: signing, ECDH and key generation stay on the constant-time code.

mod field;
mod mul;
mod point;
mod table;

use crate::Error;
use crate::ecdsa::{Signature, digest_scalar};
use crate::keys::PublicKey;

/// [`crate::ecdsa::verify_prehash`] in variable time, for a key, a digest and a signature that
/// are all public: the same verdicts for a third of the work.
pub fn verify_prehash(key: &PublicKey, digest: &[u8], signature: &Signature) -> Result<(), Error> {
    let s_inv = signature.s().invert();
    let u1 = digest_scalar(digest).mul(&s_inv);
    let u2 = signature.r().mul(&s_inv);
    let sum = mul::double_mul(&u1.to_canonical(), &u2.to_canonical(), key.point());
    if mul::x_matches(&sum, &signature.r().to_canonical()) {
        Ok(())
    } else {
        Err(Error::VerificationFailed)
    }
}
