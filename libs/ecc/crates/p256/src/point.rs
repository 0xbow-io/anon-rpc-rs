use ecc_field::Choice;

use crate::field::FieldElement;

const B: FieldElement = FieldElement::from_canonical_const(&[
    0x3bce_3c3e_27d2_604b,
    0x651d_06b0_cc53_b0f6,
    0xb3eb_bd55_7698_86bc,
    0x5ac6_35d8_aa3a_93e7,
]);

pub(crate) const GX: FieldElement = FieldElement::from_canonical_const(&[
    0xf4a1_3945_d898_c296,
    0x7703_7d81_2deb_33a0,
    0xf8bc_e6e5_63a4_40f2,
    0x6b17_d1f2_e12c_4247,
]);

pub(crate) const GY: FieldElement = FieldElement::from_canonical_const(&[
    0xcbb6_4068_37bf_51f5,
    0x2bce_3357_6b31_5ece,
    0x8ee7_eb4a_7c0f_9e16,
    0x4fe3_42e2_fe1a_7f9b,
]);

const _: () = assert!(satisfies_equation_vartime(&GX, &GY), "G is on the curve");

pub(crate) const fn equation_right(x: &FieldElement) -> FieldElement {
    let three_x = x.double().add(x);
    x.square().mul(x).sub(&three_x).add(&B)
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
        let t3 = x1.add(y1);
        let t4 = x2.add(y2);
        let t3 = t3.mul(&t4);
        let t4 = t0.add(&t1);
        let t3 = t3.sub(&t4);
        let t4 = y1.add(z1);
        let x3 = y2.add(z2);
        let t4 = t4.mul(&x3);
        let x3 = t1.add(&t2);
        let t4 = t4.sub(&x3);
        let x3 = x1.add(z1);
        let y3 = x2.add(z2);
        let x3 = x3.mul(&y3);
        let y3 = t0.add(&t2);
        let y3 = x3.sub(&y3);
        Self::add_tail(&t0, &t1, &t2, &t3, &t4, &y3)
    }

    pub(crate) const fn add_affine(&self, x2: &FieldElement, y2: &FieldElement) -> Self {
        let (x1, y1, z1) = (&self.x, &self.y, &self.z);
        let t0 = x1.mul(x2);
        let t1 = y1.mul(y2);
        let t3 = x2.add(y2);
        let t4 = x1.add(y1);
        let t3 = t3.mul(&t4);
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
        let z3 = B.mul(t2);
        let x3 = y3.sub(&z3);
        let z3 = x3.add(&x3);
        let x3 = x3.add(&z3);
        let z3 = t1.sub(&x3);
        let x3 = t1.add(&x3);
        let y3 = B.mul(y3);
        let t1 = t2.add(t2);
        let t2 = t1.add(t2);
        let y3 = y3.sub(&t2);
        let y3 = y3.sub(t0);
        let t1 = y3.add(&y3);
        let y3 = t1.add(&y3);
        let t1 = t0.add(t0);
        let t0 = t1.add(t0);
        let t0 = t0.sub(&t2);
        let t1 = t4.mul(&y3);
        let t2 = t0.mul(&y3);
        let y3 = x3.mul(&z3);
        let y3 = y3.add(&t2);
        let x3 = t3.mul(&x3);
        let x3 = x3.sub(&t1);
        let z3 = t4.mul(&z3);
        let t1 = t3.mul(&t0);
        let z3 = z3.add(&t1);
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    #[must_use]
    pub const fn double(&self) -> Self {
        let (x, y, z) = (&self.x, &self.y, &self.z);
        let t0 = x.square();
        let t1 = y.square();
        let t2 = z.square();
        let t3 = x.mul(y);
        let t3 = t3.add(&t3);
        let z3 = x.mul(z);
        let z3 = z3.add(&z3);
        let y3 = B.mul(&t2);
        let y3 = y3.sub(&z3);
        let x3 = y3.add(&y3);
        let y3 = x3.add(&y3);
        let x3 = t1.sub(&y3);
        let y3 = t1.add(&y3);
        let y3 = x3.mul(&y3);
        let x3 = x3.mul(&t3);
        let t3 = t2.add(&t2);
        let t2 = t2.add(&t3);
        let z3 = B.mul(&z3);
        let z3 = z3.sub(&t2);
        let z3 = z3.sub(&t0);
        let t3 = z3.add(&z3);
        let z3 = z3.add(&t3);
        let t3 = t0.add(&t0);
        let t0 = t3.add(&t0);
        let t0 = t0.sub(&t2);
        let t0 = t0.mul(&z3);
        let y3 = y3.add(&t0);
        let t0 = y.mul(z);
        let t0 = t0.add(&t0);
        let z3 = t0.mul(&z3);
        let x3 = x3.sub(&z3);
        let z3 = t0.mul(&t1);
        let z3 = z3.add(&z3);
        let z3 = z3.add(&z3);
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
}
