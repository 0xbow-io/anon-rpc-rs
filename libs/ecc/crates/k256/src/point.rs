use ecc_field::Choice;

use crate::field::FieldElement;

const B: FieldElement = FieldElement::from_canonical_const(&[7, 0, 0, 0]);

const B3: u16 = 21;

pub(crate) const GX: FieldElement = FieldElement::from_canonical_const(&[
    0x59f2_815b_16f8_1798,
    0x029b_fcdb_2dce_28d9,
    0x55a0_6295_ce87_0b07,
    0x79be_667e_f9dc_bbac,
]);

pub(crate) const GY: FieldElement = FieldElement::from_canonical_const(&[
    0x9c47_d08f_fb10_d4b8,
    0xfd17_b448_a685_5419,
    0x5da4_fbfc_0e11_08a8,
    0x483a_da77_26a3_c465,
]);

const _: () = assert!(satisfies_equation_vartime(&GX, &GY), "G is on the curve");

pub(crate) const fn equation_right(x: &FieldElement) -> FieldElement {
    x.square().mul(x).add(&B)
}

pub(crate) fn satisfies_equation(x: &FieldElement, y: &FieldElement) -> Choice {
    y.square().ct_eq(&equation_right(x))
}

pub(crate) const fn satisfies_equation_vartime(x: &FieldElement, y: &FieldElement) -> bool {
    y.square().eq_vartime(&equation_right(x))
}

#[derive(Clone, Copy)]
pub struct ProjectivePoint {
    pub(crate) x: FieldElement,
    pub(crate) y: FieldElement,
    pub(crate) z: FieldElement,
}

impl core::fmt::Debug for ProjectivePoint {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("ProjectivePoint(..)")
    }
}

impl ProjectivePoint {
    pub const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
        z: FieldElement::ZERO,
    };

    pub const GENERATOR: Self = Self::from_affine(&GX, &GY);

    pub(crate) const fn from_affine(x: &FieldElement, y: &FieldElement) -> Self {
        Self {
            x: *x,
            y: *y,
            z: FieldElement::ONE,
        }
    }

    #[must_use]
    pub const fn add(&self, other: &Self) -> Self {
        let (x1, y1, z1, x2, y2, z2) = (&self.x, &self.y, &self.z, &other.x, &other.y, &other.z);
        let t0 = x1.mul(x2);
        let t1 = y1.mul(y2);
        let t2 = z1.mul(z2);
        let t3 = x1.add_unreduced(y1);
        let t4 = x2.add_unreduced(y2);
        let t3 = t3.mul_unreduced(&t4);
        let t4 = t0.add(&t1);
        let t3 = t3.sub(&t4);
        let t4 = y1.add_unreduced(z1);
        let x3 = y2.add_unreduced(z2);
        let t4 = t4.mul_unreduced(&x3);
        let x3 = t1.add(&t2);
        let t4 = t4.sub(&x3);
        let x3 = x1.add_unreduced(z1);
        let y3 = x2.add_unreduced(z2);
        let x3 = x3.mul_unreduced(&y3);
        let y3 = t0.add(&t2);
        let y3 = x3.sub(&y3);
        Self::add_tail(&t0, &t1, &t2, &t3, &t4, &y3)
    }

    pub(crate) const fn add_affine(&self, x2: &FieldElement, y2: &FieldElement) -> Self {
        let (x1, y1, z1) = (&self.x, &self.y, &self.z);
        let t0 = x1.mul(x2);
        let t1 = y1.mul(y2);
        let t3 = x2.add_unreduced(y2);
        let t4 = x1.add_unreduced(y1);
        let t3 = t3.mul_unreduced(&t4);
        let t4 = t0.add(&t1);
        let t3 = t3.sub(&t4);
        let t4 = y2.mul(z1);
        let t4 = t4.add(y1);
        let y3 = x2.mul(z1);
        let y3 = y3.add(x1);
        Self::add_tail(&t0, &t1, z1, &t3, &t4, &y3)
    }

    const fn add_tail(
        t0: &FieldElement,
        t1: &FieldElement,
        t2: &FieldElement,
        t3: &FieldElement,
        t4: &FieldElement,
        y3: &FieldElement,
    ) -> Self {
        let t0 = t0.mul_small(3);
        let t2 = t2.mul_small(B3);
        let z3 = t1.add_unreduced(&t2);
        let t1 = t1.sub_unreduced(&t2);
        let y3 = y3.mul_small(B3);
        let x3 = t4.mul(&y3);
        let t2 = t1.mul(t3);
        let x3 = t2.sub(&x3);
        let y3 = y3.mul(&t0);
        let t1 = t1.mul_unreduced(&z3);
        let y3 = t1.add(&y3);
        let t0 = t0.mul(t3);
        let z3 = z3.mul(t4);
        let z3 = z3.add(&t0);
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    #[must_use]
    pub const fn double(&self) -> Self {
        let (x, y, z) = (&self.x, &self.y, &self.z);
        let t0 = y.square();
        let z3 = t0.mul_small(8);
        let t1 = y.mul(z);
        let t2 = z.square();
        let t2 = t2.mul_small(B3);
        let x3 = t2.mul(&z3);
        let y3 = t0.add_unreduced(&t2);
        let z3 = t1.mul(&z3);
        let t2 = t2.mul_small(3);
        let t0 = t0.sub_unreduced(&t2);
        let y3 = t0.mul_unreduced(&y3);
        let y3 = x3.add(&y3);
        let t1 = x.mul(y);
        let x3 = t0.mul(&t1);
        let x3 = x3.add(&x3);
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    #[must_use]
    pub const fn neg(&self) -> Self {
        Self {
            x: self.x,
            y: self.y.neg(),
            z: self.z,
        }
    }

    #[must_use]
    pub fn is_identity(&self) -> Choice {
        self.z.is_zero()
    }

    #[must_use]
    pub fn ct_eq(&self, other: &Self) -> Choice {
        let x = self.x.mul(&other.z).ct_eq(&other.x.mul(&self.z));
        let y = self.y.mul(&other.z).ct_eq(&other.y.mul(&self.z));
        x.and(y)
    }

    #[must_use]
    pub const fn select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            x: FieldElement::select(&a.x, &b.x, choice),
            y: FieldElement::select(&a.y, &b.y, choice),
            z: FieldElement::select(&a.z, &b.z, choice),
        }
    }

    pub(crate) fn to_affine_coordinates(self) -> (FieldElement, FieldElement, Choice) {
        let z_inv = self.z.invert();
        (self.x.mul(&z_inv), self.y.mul(&z_inv), self.is_identity())
    }

    pub(crate) const fn to_affine_vartime(self) -> (FieldElement, FieldElement) {
        assert!(
            !self.z.eq_vartime(&FieldElement::ZERO),
            "the point is not the identity"
        );
        let z_inv = self.z.invert_vartime();
        (self.x.mul(&z_inv), self.y.mul(&z_inv))
    }
}
