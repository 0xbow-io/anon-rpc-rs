use ct_wipe::Wipe;
use ecc_field::dit;

use crate::Error;
use crate::field::{FIELD_BYTES, LIMBS, Scalar, order};
use crate::mul::{mul_base, mul_variable};
use crate::sec1::{AffinePoint, Point};

pub struct SecretKey {
    scalar: Scalar,
}

#[derive(Clone, Copy, Debug)]
pub struct PublicKey {
    point: AffinePoint,
}

pub struct SharedSecret {
    bytes: [u8; FIELD_BYTES],
}

impl core::fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SecretKey(..)")
    }
}

impl core::fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SharedSecret(..)")
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        self.scalar.wipe();
    }
}

impl Drop for SharedSecret {
    fn drop(&mut self) {
        self.bytes.wipe();
    }
}

impl SecretKey {
    pub fn from_bytes(bytes: &[u8; FIELD_BYTES]) -> Result<Self, Error> {
        let _dit = dit::Guard::set();
        let (scalar, below) = Scalar::from_be_bytes(bytes);
        if below.and(scalar.is_zero().complement()).to_bool() {
            Ok(Self { scalar })
        } else {
            Err(Error::InvalidScalar)
        }
    }

    #[must_use]
    pub fn to_bytes(&self) -> [u8; FIELD_BYTES] {
        let mut out = [0u8; FIELD_BYTES];
        self.scalar.write_be_bytes(&mut out);
        out
    }

    #[must_use]
    pub fn scalar(&self) -> &Scalar {
        &self.scalar
    }

    #[must_use]
    pub fn public_key(&self) -> PublicKey {
        let _dit = dit::Guard::set();
        let (x, y, identity) = mul_base(&self.scalar).to_affine();
        assert!(
            !identity.to_bool(),
            "dG is not the identity for d in [1, n - 1]"
        );
        PublicKey {
            point: AffinePoint::from_coordinates_unchecked(x, y),
        }
    }

    pub fn diffie_hellman(&self, peer: &PublicKey) -> Result<SharedSecret, Error> {
        let _dit = dit::Guard::set();
        let (x, _, identity) = mul_variable(&peer.point.projective(), &self.scalar).to_affine();
        if identity.to_bool() {
            return Err(Error::Identity);
        }
        let mut bytes = [0u8; FIELD_BYTES];
        x.write_be_bytes(&mut bytes);
        Ok(SharedSecret { bytes })
    }
}

impl PublicKey {
    pub fn from_sec1(bytes: &[u8]) -> Result<Self, Error> {
        match Point::from_sec1(bytes)? {
            Point::Identity => Err(Error::Identity),
            Point::Affine(affine) => Ok(Self { point: affine }),
        }
    }

    pub fn from_coordinates(x: &[u8; FIELD_BYTES], y: &[u8; FIELD_BYTES]) -> Result<Self, Error> {
        AffinePoint::from_coordinates(x, y).map(|affine| Self { point: affine })
    }

    pub fn check_order(&self) -> Result<(), Error> {
        let mut n_minus_one = *order();
        n_minus_one[0] -= 1;
        let (k, below) = Scalar::from_canonical(&n_minus_one);
        assert!(below.to_bool(), "n - 1 is below n");
        let q = self.point.projective();
        if mul_variable(&q, &k).add(&q).is_identity().to_bool() {
            Ok(())
        } else {
            Err(Error::WrongOrder)
        }
    }

    #[must_use]
    pub fn point(&self) -> &AffinePoint {
        &self.point
    }
}

impl SharedSecret {
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; FIELD_BYTES] {
        &self.bytes
    }
}

const _: () = assert!(LIMBS * 8 == FIELD_BYTES, "a scalar fills its limbs");
