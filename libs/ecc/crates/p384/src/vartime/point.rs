use crate::field::{FieldElement, mul, square};

const ZERO: FieldElement = FieldElement::ZERO;

const ONE: FieldElement = FieldElement::ONE;

const fn is_zero(value: &FieldElement) -> bool {
    value.eq_vartime(&ZERO)
}

#[derive(Clone, Copy)]
pub(crate) struct Affine {
    pub(crate) x: FieldElement,
    pub(crate) y: FieldElement,
}

impl Affine {
    #[must_use]
    pub(crate) const fn neg(&self) -> Self {
        Self {
            x: self.x,
            y: self.y.neg(),
        }
    }

    #[must_use]
    pub(crate) const fn jacobian(&self) -> Jacobian {
        Jacobian {
            x: self.x,
            y: self.y,
            z: ONE,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Jacobian {
    pub(crate) x: FieldElement,
    pub(crate) y: FieldElement,
    pub(crate) z: FieldElement,
}

impl Jacobian {
    pub(crate) const IDENTITY: Self = Self {
        x: ONE,
        y: ONE,
        z: ZERO,
    };

    #[must_use]
    pub(crate) const fn is_identity(&self) -> bool {
        is_zero(&self.z)
    }

    #[must_use]
    pub(crate) const fn neg(&self) -> Self {
        Self {
            x: self.x,
            y: self.y.neg(),
            z: self.z,
        }
    }

    #[must_use]
    pub(crate) const fn double(&self) -> Self {
        let delta = square(&self.z);
        let gamma = square(&self.y);
        let beta = mul(&self.x, &gamma);
        let alpha = mul(&self.x.sub(&delta), &self.x.add(&delta));
        let alpha = alpha.double().add(&alpha);
        let beta4 = beta.double().double();
        let x3 = square(&alpha).sub(&beta4.double());
        let z3 = mul(&self.y, &self.z).double();
        let gamma8 = square(&gamma).double().double().double();
        let y3 = mul(&alpha, &beta4.sub(&x3)).sub(&gamma8);
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    #[must_use]
    pub(crate) const fn add(&self, other: &Self) -> Self {
        if self.is_identity() {
            return *other;
        }
        if other.is_identity() {
            return *self;
        }
        let z1z1 = square(&self.z);
        let z2z2 = square(&other.z);
        let u1 = mul(&self.x, &z2z2);
        let u2 = mul(&other.x, &z1z1);
        let s1 = mul(&self.y, &mul(&other.z, &z2z2));
        let s2 = mul(&other.y, &mul(&self.z, &z1z1));
        let h = u2.sub(&u1);
        let r = s2.sub(&s1);
        if is_zero(&h) {
            return if is_zero(&r) {
                self.double()
            } else {
                Self::IDENTITY
            };
        }
        let z3 = mul(&mul(&self.z, &other.z), &h);
        finish(&h, &r, &u1, &s1, z3)
    }

    #[must_use]
    pub(crate) const fn add_affine(&self, other: &Affine) -> Self {
        if self.is_identity() {
            return other.jacobian();
        }
        let z1z1 = square(&self.z);
        let u2 = mul(&other.x, &z1z1);
        let s2 = mul(&other.y, &mul(&self.z, &z1z1));
        let h = u2.sub(&self.x);
        let r = s2.sub(&self.y);
        if is_zero(&h) {
            return if is_zero(&r) {
                self.double()
            } else {
                Self::IDENTITY
            };
        }
        let z3 = mul(&self.z, &h);
        finish(&h, &r, &self.x, &self.y, z3)
    }

    #[must_use]
    pub(crate) const fn x_is(&self, x: &FieldElement) -> bool {
        !self.is_identity() && mul(x, &square(&self.z)).eq_vartime(&self.x)
    }
}

const fn finish(
    h: &FieldElement,
    r: &FieldElement,
    u1: &FieldElement,
    s1: &FieldElement,
    z3: FieldElement,
) -> Jacobian {
    let hh = square(h);
    let hhh = mul(h, &hh);
    let v = mul(u1, &hh);
    let x3 = square(r).sub(&hhh).sub(&v.double());
    let y3 = mul(r, &v.sub(&x3)).sub(&mul(s1, &hhh));
    Jacobian {
        x: x3,
        y: y3,
        z: z3,
    }
}
