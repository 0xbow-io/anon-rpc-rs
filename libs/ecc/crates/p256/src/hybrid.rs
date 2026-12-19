use ecc_field::{Choice, dit};

use crate::Error;
use crate::field::{FIELD_BYTES, Scalar};
use crate::mul::{mul_base, mul_variable};
use crate::point::ProjectivePoint;
use crate::sec1::{AffinePoint, Point, UNCOMPRESSED_BYTES};

pub const NSEED: usize = 128;
pub const NSCALAR: usize = FIELD_BYTES;
pub const NELEM: usize = UNCOMPRESSED_BYTES;
pub const NSS: usize = FIELD_BYTES;

pub const GENERATOR: [u8; NELEM] = AffinePoint::GENERATOR.to_uncompressed();

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `is_generator_spec` proves every index in range"
)]
fn is_generator(element: &[u8]) -> bool {
    if element.len() != NELEM {
        return false;
    }
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `NELEM`.
    while i < NELEM {
        if element[i] != GENERATOR[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `random_scalar_spec` proves every index in range"
)]
pub fn random_scalar(seed: &[u8]) -> Result<Scalar, Error> {
    let _dit = dit::Guard::set();
    let first_len = seed.len().min(NSCALAR);
    let (mut scalar, mut found) = window_scalar(&seed[..first_len]);
    let mut start = NSCALAR;
    // Bound: `start` rises by `NSCALAR` each pass and stops at `seed.len()`.
    while start + NSCALAR <= seed.len() {
        let (candidate, valid) = window_scalar(&seed[start..start + NSCALAR]);
        let take = valid.and(found.complement());
        scalar = Scalar::select(&scalar, &candidate, take);
        found = found.or(valid);
        start += NSCALAR;
    }
    if found.to_bool() {
        Ok(scalar)
    } else {
        Err(Error::RejectionSamplingFailed)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `window_scalar_spec` proves every index in range"
)]
fn window_scalar(window: &[u8]) -> (Scalar, Choice) {
    assert!(
        window.len() <= NSCALAR,
        "a window is at most Nscalar octets"
    );
    let mut padded = [0u8; NSCALAR];
    padded[NSCALAR - window.len()..].copy_from_slice(window);
    let (scalar, below) = Scalar::from_be_bytes(&padded);
    (scalar, below.and(scalar.is_zero().complement()))
}

pub fn exp(element: &[u8], scalar: &Scalar) -> Result<[u8; NELEM], Error> {
    let decoded = decode_element(element)?;
    let _dit = dit::Guard::set();
    let product = if is_generator(element) {
        mul_base(scalar)
    } else {
        mul_variable(&decoded.projective(), scalar)
    };
    encode_finite(&product)
}

pub fn element_to_shared_secret(element: &[u8]) -> Result<[u8; NSS], Error> {
    decode_element(element).map(|affine| affine.x_bytes())
}

fn decode_element(element: &[u8]) -> Result<AffinePoint, Error> {
    if element.len() != NELEM {
        return Err(Error::InvalidEncoding);
    }
    match Point::from_sec1(element)? {
        Point::Affine(affine) => Ok(affine),
        Point::Identity => Err(Error::InvalidEncoding),
    }
}

fn encode_finite(product: &ProjectivePoint) -> Result<[u8; NELEM], Error> {
    let (x, y, identity) = product.to_affine_coordinates();
    if identity.to_bool() {
        return Err(Error::Identity);
    }
    Ok(AffinePoint::from_coordinates_unchecked(x, y).to_uncompressed())
}
