use ct_wipe::{Plain, Wipe};

use crate::{AffinePoint, FieldElement, Point, ProjectivePoint};

impl Default for FieldElement {
    fn default() -> Self {
        Self::ZERO
    }
}

impl Plain for FieldElement {}

impl FieldElement {
    pub fn wipe(&mut self) {
        Wipe::wipe(self);
        assert!(self.is_zero().to_bool(), "a wiped field element is zero");
    }
}

impl Default for ProjectivePoint {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl Plain for ProjectivePoint {}

impl ProjectivePoint {
    pub fn wipe(&mut self) {
        Wipe::wipe(self);
        assert!(
            self.is_identity().to_bool(),
            "a wiped projective point is the identity"
        );
    }
}

impl Wipe for AffinePoint {
    fn wipe(&mut self) {
        self.x.wipe();
        self.y.wipe();
        *self = Self::GENERATOR;
    }
}

impl AffinePoint {
    pub fn wipe(&mut self) {
        Wipe::wipe(self);
        assert!(
            self.to_uncompressed() == Self::GENERATOR.to_uncompressed(),
            "a wiped affine point is the generator"
        );
    }
}

impl Wipe for Point {
    fn wipe(&mut self) {
        *self = Self::Affine(AffinePoint::GENERATOR);
        if let Self::Affine(point) = self {
            point.wipe();
        }
    }
}

impl Point {
    pub fn wipe(&mut self) {
        Wipe::wipe(self);
        assert!(
            matches!(self, Self::Affine(point)
                if point.to_uncompressed() == AffinePoint::GENERATOR.to_uncompressed()),
            "a wiped point is the affine generator"
        );
    }
}
