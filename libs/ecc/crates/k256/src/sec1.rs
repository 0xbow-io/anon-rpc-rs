use ecc_field::Choice;

use crate::Error;
use crate::field::{FIELD_BYTES, FieldElement, sqrt};
use crate::point::{GX, GY, ProjectivePoint, equation_right, satisfies_equation};

pub const COMPRESSED_BYTES: usize = FIELD_BYTES + 1;
pub const UNCOMPRESSED_BYTES: usize = 2 * FIELD_BYTES + 1;

const TAG_IDENTITY: u8 = 0x00;
const TAG_EVEN: u8 = 0x02;
const TAG_ODD: u8 = 0x03;
const TAG_UNCOMPRESSED: u8 = 0x04;

#[derive(Clone, Copy)]
pub struct AffinePoint {
    pub(crate) x: FieldElement,
    pub(crate) y: FieldElement,
}

impl core::fmt::Debug for AffinePoint {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("AffinePoint(..)")
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Point {
    Identity,
    Affine(AffinePoint),
}

impl AffinePoint {
    pub const GENERATOR: Self = Self { x: GX, y: GY };

    pub(crate) const fn from_coordinates_unchecked(x: FieldElement, y: FieldElement) -> Self {
        Self { x, y }
    }

    pub fn from_coordinates(x: &[u8; FIELD_BYTES], y: &[u8; FIELD_BYTES]) -> Result<Self, Error> {
        let (x, x_below) = FieldElement::from_be_bytes(x);
        let (y, y_below) = FieldElement::from_be_bytes(y);
        if !x_below.and(y_below).to_bool() {
            return Err(Error::CoordinateOutOfRange);
        }
        if !satisfies_equation(&x, &y).to_bool() {
            return Err(Error::NotOnCurve);
        }
        Ok(Self { x, y })
    }

    #[must_use]
    pub const fn projective(&self) -> ProjectivePoint {
        ProjectivePoint::from_affine(&self.x, &self.y)
    }

    #[must_use]
    pub const fn x(&self) -> &FieldElement {
        &self.x
    }

    #[must_use]
    pub const fn y(&self) -> &FieldElement {
        &self.y
    }

    #[must_use]
    pub fn x_bytes(&self) -> [u8; FIELD_BYTES] {
        let mut out = [0u8; FIELD_BYTES];
        self.x.write_be_bytes(&mut out);
        out
    }

    #[must_use]
    pub fn y_bytes(&self) -> [u8; FIELD_BYTES] {
        let mut out = [0u8; FIELD_BYTES];
        self.y.write_be_bytes(&mut out);
        out
    }

    #[must_use]
    pub fn to_uncompressed(&self) -> [u8; UNCOMPRESSED_BYTES] {
        let mut out = [0u8; UNCOMPRESSED_BYTES];
        out[0] = TAG_UNCOMPRESSED;
        let (x, y) = out.split_at_mut(1 + FIELD_BYTES);
        self.x.write_be_bytes(x.split_at_mut(1).1);
        self.y.write_be_bytes(y);
        out
    }

    #[must_use]
    pub fn to_compressed(&self) -> [u8; COMPRESSED_BYTES] {
        let mut out = [0u8; COMPRESSED_BYTES];
        out[0] = TAG_EVEN | (self.y.to_canonical()[0] & 1).to_le_bytes()[0];
        self.x.write_be_bytes(&mut out[1..]);
        out
    }
}

impl Point {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `from_sec1_spec` proves every index in range"
    )]
    pub fn from_sec1(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.is_empty() {
            return Err(Error::InvalidEncoding);
        }
        match (bytes.len(), bytes[0]) {
            (1, TAG_IDENTITY) => Ok(Self::Identity),
            (COMPRESSED_BYTES, tag @ (TAG_EVEN | TAG_ODD)) => {
                let x: &[u8; FIELD_BYTES] =
                    bytes[1..].try_into().map_err(|_| Error::InvalidEncoding)?;
                decompress(x, tag == TAG_ODD).map(Self::Affine)
            }
            (UNCOMPRESSED_BYTES, TAG_UNCOMPRESSED) => {
                let (x, y) = bytes[1..].split_at(FIELD_BYTES);
                let x: &[u8; FIELD_BYTES] = x.try_into().map_err(|_| Error::InvalidEncoding)?;
                let y: &[u8; FIELD_BYTES] = y.try_into().map_err(|_| Error::InvalidEncoding)?;
                AffinePoint::from_coordinates(x, y).map(Self::Affine)
            }
            _ => Err(Error::InvalidEncoding),
        }
    }

    #[must_use]
    pub const fn projective(&self) -> ProjectivePoint {
        match self {
            Self::Identity => ProjectivePoint::IDENTITY,
            Self::Affine(affine) => affine.projective(),
        }
    }
}

impl ProjectivePoint {
    #[must_use]
    pub fn to_point(&self) -> Point {
        let (x, y, identity) = self.to_affine_coordinates();
        if identity.to_bool() {
            Point::Identity
        } else {
            Point::Affine(AffinePoint::from_coordinates_unchecked(x, y))
        }
    }
}

pub(crate) fn decompress(x: &[u8; FIELD_BYTES], odd: bool) -> Result<AffinePoint, Error> {
    let (x, below) = FieldElement::from_be_bytes(x);
    if !below.to_bool() {
        return Err(Error::CoordinateOutOfRange);
    }
    let (beta, is_square) = sqrt(&equation_right(&x));
    if !is_square.to_bool() {
        return Err(Error::NotOnCurve);
    }
    let same = Choice::from_eq(beta.is_odd().mask() & 1, u64::from(odd));
    let y = FieldElement::select(&beta.neg(), &beta, same);
    Ok(AffinePoint { x, y })
}
