//! Jacobian points `(X : Y : Z)` standing for `(X / Z^2, Y / Z^3)`, the identity at `Z = 0`, with
//! the a = -3 formulas of the Explicit-Formulas Database. The formulas aren't complete: `add`
//! and `add_affine` branch to a doubling or to the identity where their operands meet, which only
//! public inputs may do.

use super::field::{
    Limbs, ONE, ZERO, add, double as double_fe, eq, is_zero, mul, neg as neg_fe, square, sub,
};

/// A point other than the identity, in affine coordinates (Montgomery form).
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

    /// dbl-2001-b: 3M + 5S. The identity (Z = 0) doubles to Z = 2YZ = 0.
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

    /// add-1998-cmo-2: 12M + 4S, branching where the operands meet.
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

    /// madd: 8M + 3S, adding a point given with Z = 1.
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

    /// True when the point stands for an affine `x` equal to the Montgomery form `x`.
    #[must_use]
    pub(crate) const fn x_is(&self, x: &Limbs) -> bool {
        !self.is_identity() && eq(&mul(x, &square(&self.z)), &self.x)
    }
}

/// The shared tail of both additions: `X3 = r^2 - H^3 - 2 U1 H^2`,
/// `Y3 = r (U1 H^2 - X3) - S1 H^3`.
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
