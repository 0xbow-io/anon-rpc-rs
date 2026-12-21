mod field;
mod mul;
mod point;
mod table;

use crate::Error;
use crate::ecdsa::{Signature, digest_scalar};
use crate::keys::PublicKey;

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
