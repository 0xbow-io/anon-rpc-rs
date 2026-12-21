use super::field::{
    Limbs, ONE, ZERO, add, double as double_fe, eq, is_zero, mul, neg as neg_fe, square, sub,
};

#[derive(Clone, Copy)]
pub(crate) struct Affine {
    pub(crate) x: Limbs,
    pub(crate) y: Limbs,
}

impl Affine {
    #[must_use]
    pub(crate) const fn neg(&self) -> Self {
        Self {
            x: self.x,
            y: neg_fe(&self.y),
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
    pub(crate) x: Limbs,
    pub(crate) y: Limbs,
    pub(crate) z: Limbs,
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
            y: neg_fe(&self.y),
            z: self.z,
        }
    }

    #[must_use]
    pub(crate) const fn double(&self) -> Self {
        let delta = square(&self.z);
        let gamma = square(&self.y);
        let beta = mul(&self.x, &gamma);
        let alpha = mul(&sub(&self.x, &delta), &add(&self.x, &delta));
        let alpha = add(&double_fe(&alpha), &alpha);
        let beta4 = double_fe(&double_fe(&beta));
        let x3 = sub(&square(&alpha), &double_fe(&beta4));
        let z3 = double_fe(&mul(&self.y, &self.z));
        let gamma2 = square(&gamma);
        let gamma8 = double_fe(&double_fe(&double_fe(&gamma2)));
        let y3 = sub(&mul(&alpha, &sub(&beta4, &x3)), &gamma8);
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
        let h = sub(&u2, &u1);
        let r = sub(&s2, &s1);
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
        let h = sub(&u2, &self.x);
        let r = sub(&s2, &self.y);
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
    pub(crate) const fn x_is(&self, x: &Limbs) -> bool {
        !self.is_identity() && eq(&mul(x, &square(&self.z)), &self.x)
    }
}

const fn finish(h: &Limbs, r: &Limbs, u1: &Limbs, s1: &Limbs, z3: Limbs) -> Jacobian {
    let hh = square(h);
    let hhh = mul(h, &hh);
    let v = mul(u1, &hh);
    let x3 = sub(&sub(&square(r), &hhh), &double_fe(&v));
    let y3 = sub(&mul(r, &sub(&v, &x3)), &mul(s1, &hhh));
    Jacobian {
        x: x3,
        y: y3,
        z: z3,
    }
}
