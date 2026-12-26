use ecc_field::Choice;

use crate::field::{FieldElement, invert, mul, square};

const B: FieldElement = FieldElement::from_canonical_const(&[
    0x2a85_c8ed_d3ec_2aef,
    0xc656_398d_8a2e_d19d,
    0x0314_088f_5013_875a,
    0x181d_9c6e_fe81_4112,
    0x988e_056b_e3f8_2d19,
    0xb331_2fa7_e23e_e7e4,
]);

pub(crate) const GX: FieldElement = FieldElement::from_canonical_const(&[
    0x3a54_5e38_7276_0ab7,
    0x5502_f25d_bf55_296c,
    0x59f7_41e0_8254_2a38,
    0x6e1d_3b62_8ba7_9b98,
    0x8eb1_c71e_f320_ad74,
    0xaa87_ca22_be8b_0537,
]);

pub(crate) const GY: FieldElement = FieldElement::from_canonical_const(&[
    0x7a43_1d7c_90ea_0e5f,
    0x0a60_b1ce_1d7e_819d,
    0xe9da_3113_b5f0_b8c0,
    0xf8f4_1dbd_289a_147c,
    0x5d9e_98bf_9292_dc29,
    0x3617_de4a_9626_2c6f,
]);

const _: () = assert!(satisfies_equation_vartime(&GX, &GY), "G is on the curve");

pub(crate) const fn equation_right(x: &FieldElement) -> FieldElement {
    let three_x = x.double().add(x);
    mul(&square(x), x).sub(&three_x).add(&B)
}

pub(crate) fn satisfies_equation(x: &FieldElement, y: &FieldElement) -> Choice {
    square(y).ct_eq(&equation_right(x))
}

pub(crate) const fn satisfies_equation_vartime(x: &FieldElement, y: &FieldElement) -> bool {
    square(y).eq_vartime(&equation_right(x))
}

#[derive(Clone, Copy)]
pub(crate) struct ProjectivePoint {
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
    pub(crate) const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
        z: FieldElement::ZERO,
    };

    pub(crate) const fn from_affine(x: &FieldElement, y: &FieldElement) -> Self {
        Self {
            x: *x,
            y: *y,
            z: FieldElement::ONE,
        }
    }

    pub(crate) const fn add(&self, other: &Self) -> Self {
        let (x1, y1, z1, x2, y2, z2) = (&self.x, &self.y, &self.z, &other.x, &other.y, &other.z);
        let t0 = mul(x1, x2);
        let t1 = mul(y1, y2);
        let t2 = mul(z1, z2);
        let t3 = x1.add(y1);
        let t4 = x2.add(y2);
        let t3 = mul(&t3, &t4);
        let t4 = t0.add(&t1);
        let t3 = t3.sub(&t4);
        let t4 = y1.add(z1);
        let x3 = y2.add(z2);
        let t4 = mul(&t4, &x3);
        let x3 = t1.add(&t2);
        let t4 = t4.sub(&x3);
        let x3 = x1.add(z1);
        let y3 = x2.add(z2);
        let x3 = mul(&x3, &y3);
        let y3 = t0.add(&t2);
        let y3 = x3.sub(&y3);
        Self::add_tail(&t0, &t1, &t2, &t3, &t4, &y3)
    }

    pub(crate) const fn add_affine(&self, x2: &FieldElement, y2: &FieldElement) -> Self {
        let (x1, y1, z1) = (&self.x, &self.y, &self.z);
        let t0 = mul(x1, x2);
        let t1 = mul(y1, y2);
        let t3 = x2.add(y2);
        let t4 = x1.add(y1);
        let t3 = mul(&t3, &t4);
        let t4 = t0.add(&t1);
        let t3 = t3.sub(&t4);
        let t4 = mul(y2, z1);
        let t4 = t4.add(y1);
        let y3 = mul(x2, z1);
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
        let z3 = mul(&B, t2);
        let x3 = y3.sub(&z3);
        let z3 = x3.add(&x3);
        let x3 = x3.add(&z3);
        let z3 = t1.sub(&x3);
        let x3 = t1.add(&x3);
        let y3 = mul(&B, y3);
        let t1 = t2.add(t2);
        let t2 = t1.add(t2);
        let y3 = y3.sub(&t2);
        let y3 = y3.sub(t0);
        let t1 = y3.add(&y3);
        let y3 = t1.add(&y3);
        let t1 = t0.add(t0);
        let t0 = t1.add(t0);
        let t0 = t0.sub(&t2);
        let t1 = mul(t4, &y3);
        let t2 = mul(&t0, &y3);
        let y3 = mul(&x3, &z3);
        let y3 = y3.add(&t2);
        let x3 = mul(t3, &x3);
        let x3 = x3.sub(&t1);
        let z3 = mul(t4, &z3);
        let t1 = mul(t3, &t0);
        let z3 = z3.add(&t1);
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    pub(crate) const fn double(&self) -> Self {
        let (x, y, z) = (&self.x, &self.y, &self.z);
        let t0 = square(x);
        let t1 = square(y);
        let t2 = square(z);
        let t3 = mul(x, y);
        let t3 = t3.add(&t3);
        let z3 = mul(x, z);
        let z3 = z3.add(&z3);
        let y3 = mul(&B, &t2);
        let y3 = y3.sub(&z3);
        let x3 = y3.add(&y3);
        let y3 = x3.add(&y3);
        let x3 = t1.sub(&y3);
        let y3 = t1.add(&y3);
        let y3 = mul(&x3, &y3);
        let x3 = mul(&x3, &t3);
        let t3 = t2.add(&t2);
        let t2 = t2.add(&t3);
        let z3 = mul(&B, &z3);
        let z3 = z3.sub(&t2);
        let z3 = z3.sub(&t0);
        let t3 = z3.add(&z3);
        let z3 = z3.add(&t3);
        let t3 = t0.add(&t0);
        let t0 = t3.add(&t0);
        let t0 = t0.sub(&t2);
        let t0 = mul(&t0, &z3);
        let y3 = y3.add(&t0);
        let t0 = mul(y, z);
        let t0 = t0.add(&t0);
        let z3 = mul(&t0, &z3);
        let x3 = x3.sub(&z3);
        let z3 = mul(&t0, &t1);
        let z3 = z3.add(&z3);
        let z3 = z3.add(&z3);
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    pub(crate) const fn negate_if(&self, negate: Choice) -> Self {
        Self {
            x: self.x,
            y: FieldElement::select(&self.y, &self.y.neg(), negate),
            z: self.z,
        }
    }

    pub(crate) fn is_identity(&self) -> Choice {
        self.z.is_zero()
    }

    pub(crate) const fn select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            x: FieldElement::select(&a.x, &b.x, choice),
            y: FieldElement::select(&a.y, &b.y, choice),
            z: FieldElement::select(&a.z, &b.z, choice),
        }
    }

    pub(crate) fn to_affine(self) -> (FieldElement, FieldElement, Choice) {
        let z_inv = invert(&self.z);
        (
            mul(&self.x, &z_inv),
            mul(&self.y, &z_inv),
            self.is_identity(),
        )
    }
}

const ZERO: FieldElement = FieldElement::ZERO;
const ONE: FieldElement = FieldElement::ONE;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `batch_to_affine_spec` proves every index in range"
)]
pub(crate) fn batch_to_affine<const M: usize>(
    points: &[ProjectivePoint; M],
) -> [(FieldElement, FieldElement, Choice); M] {
    let mut out = [(ZERO, ZERO, Choice::FALSE); M];
    if M == 0 {
        return out;
    }
    let mut z = [ONE; M];
    let mut prefix = [ONE; M];
    z[0] = batch_z(&points[0]);
    prefix[0] = z[0];
    let mut i = 1;
    // Bound: `i` rises by one each pass and stops at `M`.
    while i < M {
        z[i] = batch_z(&points[i]);
        prefix[i] = mul(&prefix[i - 1], &z[i]);
        i += 1;
    }
    let mut remaining = invert(&prefix[M - 1]);
    let mut i = M - 1;
    // Bound: `i` falls by one each pass and stops at 0.
    while i > 0 {
        let z_inv = mul(&remaining, &prefix[i - 1]);
        remaining = mul(&remaining, &z[i]);
        out[i] = batch_affine(&points[i], &z_inv);
        i -= 1;
    }
    out[0] = batch_affine(&points[0], &remaining);
    out
}

fn batch_z(projective: &ProjectivePoint) -> FieldElement {
    FieldElement::select(&projective.z, &ONE, projective.is_identity())
}

fn batch_affine(
    projective: &ProjectivePoint,
    z_inv: &FieldElement,
) -> (FieldElement, FieldElement, Choice) {
    let identity = projective.is_identity();
    (
        FieldElement::select(&mul(&projective.x, z_inv), &ZERO, identity),
        FieldElement::select(&mul(&projective.y, z_inv), &ZERO, identity),
        identity,
    )
}
