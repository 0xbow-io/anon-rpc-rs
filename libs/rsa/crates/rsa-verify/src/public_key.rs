use core::fmt;

use crate::integer::{less_than, strip_leading_zeros};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyError {
    ModulusEven,
    ExponentTooSmall,
    ExponentTooLarge,
    ExponentEven,
}

impl fmt::Display for KeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ModulusEven => "RSA modulus is even",
            Self::ExponentTooSmall => "RSA public exponent below 3",
            Self::ExponentTooLarge => "RSA public exponent above n - 1",
            Self::ExponentEven => "RSA public exponent is even",
        })
    }
}

impl core::error::Error for KeyError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicKey<'a> {
    n: &'a [u8],
    e: &'a [u8],
}

impl<'a> PublicKey<'a> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `new_spec` proves every index in range"
    )]
    pub fn new(n: &'a [u8], e: &'a [u8]) -> Result<Self, KeyError> {
        let n = strip_leading_zeros(n);
        let e = strip_leading_zeros(e);
        if n.is_empty() || n[n.len() - 1] & 1 == 0 {
            return Err(KeyError::ModulusEven);
        }
        if e.is_empty() || (e.len() == 1 && e[0] < 3) {
            return Err(KeyError::ExponentTooSmall);
        }
        if !less_than(e, n) {
            return Err(KeyError::ExponentTooLarge);
        }
        if e[e.len() - 1] & 1 == 0 {
            return Err(KeyError::ExponentEven);
        }
        Ok(Self { n, e })
    }

    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `modulus_bits_spec` proves every index in range"
    )]
    pub const fn modulus_bits(&self) -> usize {
        8 * self.n.len() - self.n[0].leading_zeros() as usize
    }

    #[must_use]
    pub const fn modulus_len(&self) -> usize {
        self.n.len()
    }

    #[must_use]
    pub const fn modulus(&self) -> &'a [u8] {
        self.n
    }

    #[must_use]
    pub const fn exponent(&self) -> &'a [u8] {
        self.e
    }
}
