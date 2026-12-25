use ct_wipe::Wipe;
use ecc_field::{dit, fault_point};

use crate::Error;
use crate::field::{FIELD_BYTES, LIMBS, Scalar, scalar_reduced};
use crate::mul::{mul_base, mul_variable};
use crate::point::ProjectivePoint;
use crate::sec1::{AffinePoint, Point};

pub struct SecretKey {
    scalar: Scalar,
    public: PublicKey,
}

#[derive(Clone, Copy, Debug)]
pub struct PublicKey {
    point: AffinePoint,
}

pub struct SharedSecret {
    bytes: [u8; FIELD_BYTES],
}

impl core::fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SharedSecret(..)")
    }
}

impl Drop for SharedSecret {
    fn drop(&mut self) {
        self.bytes.wipe();
    }
}

impl SharedSecret {
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; FIELD_BYTES] {
        &self.bytes
    }
}

impl core::fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SecretKey(..)")
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        self.scalar.wipe();
    }
}

impl Clone for SecretKey {
    fn clone(&self) -> Self {
        Self {
            scalar: self.scalar,
            public: self.public,
        }
    }
}

impl SecretKey {
    pub fn from_bytes(bytes: &[u8; FIELD_BYTES]) -> Result<Self, Error> {
        let _dit = dit::Guard::set();
        let (scalar, below) = Scalar::from_be_bytes(bytes);
        if below.and(scalar.is_zero().complement()).to_bool() {
            Self::with_public(scalar)
        } else {
            Err(Error::InvalidScalar)
        }
    }

    pub fn from_scalar(scalar: &Scalar) -> Result<Self, Error> {
        let _dit = dit::Guard::set();
        if scalar.is_zero().to_bool() {
            Err(Error::InvalidScalar)
        } else {
            Self::with_public(*scalar)
        }
    }

    fn with_public(scalar: Scalar) -> Result<Self, Error> {
        let mut d = scalar;
        fault_point!("keys.d", &mut d);
        let first = mul_base(&d);
        d.wipe();
        let Point::Affine(affine) = first.to_point() else {
            return Err(Error::FaultDetected);
        };
        let mut encoded = affine.to_uncompressed();
        fault_point!("keys.q", &mut encoded);
        let Ok(public) = PublicKey::from_sec1(&encoded) else {
            return Err(Error::FaultDetected);
        };
        if public
            .point
            .projective()
            .ct_eq(&mul_base(&scalar))
            .to_bool()
        {
            Ok(Self { scalar, public })
        } else {
            Err(Error::FaultDetected)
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
    pub const fn public_key(&self) -> PublicKey {
        self.public
    }

    pub fn diffie_hellman(&self, peer: &PublicKey) -> Result<SharedSecret, Error> {
        let _dit = dit::Guard::set();
        let (x, _, identity) =
            mul_variable(&peer.point.projective(), &self.scalar).to_affine_coordinates();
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

    #[must_use]
    pub const fn from_affine(point: AffinePoint) -> Self {
        Self { point }
    }

    #[must_use]
    pub const fn point(&self) -> &AffinePoint {
        &self.point
    }
}

impl ProjectivePoint {
    #[must_use]
    pub fn mul(&self, k: &Scalar) -> Self {
        let _dit = dit::Guard::set();
        mul_variable(self, k)
    }

    #[must_use]
    pub fn mul_base(k: &Scalar) -> Self {
        let _dit = dit::Guard::set();
        mul_base(k)
    }
}

#[must_use]
pub fn reduce_scalar(bytes: &[u8; FIELD_BYTES]) -> Scalar {
    scalar_reduced(bytes)
}

const _: () = assert!(LIMBS * 8 == FIELD_BYTES, "a scalar fills its limbs");
