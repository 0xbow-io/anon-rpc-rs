use ecc_field::{Choice, limbs_from_be_bytes, limbs_to_be_bytes};

const M52: u64 = 0xf_ffff_ffff_ffff;

const M48: u64 = 0xffff_ffff_ffff;

const C: u64 = 0x1_0000_03d1;

const R: u64 = C << 4;

const P: [u64; 5] = [0xf_fffe_ffff_fc2f, M52, M52, M52, M48];

const P4: [u64; 5] = [4 * P[0], 4 * P[1], 4 * P[2], 4 * P[3], 4 * P[4]];

#[cfg(not(target_arch = "wasm32"))]
#[inline]
const fn wide(a: u64, b: u64) -> u128 {
    a as u128 * b as u128
}

#[cfg(target_arch = "wasm32")]
#[inline]
const fn wide(a: u64, b: u64) -> u128 {
    const LOW: u64 = 0xffff_ffff;
    let (a0, a1, b0, b1) = (a & LOW, a >> 32, b & LOW, b >> 32);
    let (p00, p01, p10, p11) = (a0 * b0, a0 * b1, a1 * b0, a1 * b1);
    let middle = (p00 >> 32) + (p01 & LOW) + (p10 & LOW);
    let lo = (p00 & LOW) | (middle << 32);
    let hi = p11 + (p01 >> 32) + (p10 >> 32) + (middle >> 32);
    (hi as u128) << 64 | lo as u128
}

#[expect(clippy::cast_possible_truncation, reason = "the masked low word")]
const fn low(x: u128) -> u64 {
    x as u64 & M52
}

#[derive(Clone, Copy)]
pub struct FieldElement {
    n: [u64; 5],
}

impl core::fmt::Debug for FieldElement {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("FieldElement(..)")
    }
}

impl FieldElement {
    pub const ZERO: Self = Self { n: [0; 5] };

    pub const ONE: Self = Self { n: [1, 0, 0, 0, 0] };

    #[inline]
    pub(crate) const fn from_u64_limbs(x: &[u64; 4]) -> Self {
        Self {
            n: [
                x[0] & M52,
                (x[0] >> 52 | x[1] << 12) & M52,
                (x[1] >> 40 | x[2] << 24) & M52,
                (x[2] >> 28 | x[3] << 36) & M52,
                x[3] >> 16,
            ],
        }
    }

    #[must_use]
    pub const fn from_canonical_const(value: &[u64; 4]) -> Self {
        assert!(
            Self::borrow_below_p(value) == 1,
            "a constant is below the modulus"
        );
        Self::from_u64_limbs(value)
    }

    #[must_use]
    pub fn from_canonical(value: &[u64; 4]) -> (Self, Choice) {
        let below = Self::below_p(value);
        let value = Self::from_u64_limbs(value);
        (Self::select(&Self::ZERO, &value, below), below)
    }

    fn below_p(value: &[u64; 4]) -> Choice {
        Choice::from_bit(Self::borrow_below_p(value))
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `borrow_below_p_spec` proves every index in range"
    )]
    const fn borrow_below_p(value: &[u64; 4]) -> u64 {
        let mut borrow = 0u64;
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `4`.
        while i < 4 {
            let (d, b1) = value[i].overflowing_sub(crate::field::P[i]);
            let (_, b2) = d.overflowing_sub(borrow);
            borrow = (b1 | b2) as u64;
            i += 1;
        }
        borrow
    }

    #[must_use]
    pub fn to_canonical(&self) -> [u64; 4] {
        let t = self.normalize().n;
        [
            t[0] | t[1] << 52,
            t[1] >> 12 | t[2] << 40,
            t[2] >> 24 | t[3] << 28,
            t[3] >> 36 | t[4] << 16,
        ]
    }

    #[must_use]
    pub fn from_be_bytes(bytes: &[u8]) -> (Self, Choice) {
        Self::from_canonical(&limbs_from_be_bytes(bytes))
    }

    pub fn write_be_bytes(&self, out: &mut [u8]) {
        limbs_to_be_bytes(&self.to_canonical(), out);
    }

    #[inline]
    const fn weak(t: [u64; 5]) -> Self {
        let [mut t0, mut t1, mut t2, mut t3, mut t4] = t;
        let x = t4 >> 48;
        t4 &= M48;
        t0 += x * C;
        t1 += t0 >> 52;
        t0 &= M52;
        t2 += t1 >> 52;
        t1 &= M52;
        t3 += t2 >> 52;
        t2 &= M52;
        t4 += t3 >> 52;
        t3 &= M52;
        Self {
            n: [t0, t1, t2, t3, t4],
        }
    }

    fn normalize(&self) -> Self {
        let [mut t0, mut t1, mut t2, mut t3, mut t4] = Self::weak(self.n).n;
        let ones = t1 & t2 & t3;
        let top = (t4 >> 48)
            | (Choice::from_eq(t4, M48)
                .and(Choice::from_eq(ones, M52))
                .and(Choice::from_bit(u64::from(
                    (P[0] - 1).overflowing_sub(t0).1,
                )))
                .mask()
                & 1);
        t0 += top * C;
        t1 += t0 >> 52;
        t0 &= M52;
        t2 += t1 >> 52;
        t1 &= M52;
        t3 += t2 >> 52;
        t2 &= M52;
        t4 += t3 >> 52;
        t3 &= M52;
        t4 &= M48;
        Self {
            n: [t0, t1, t2, t3, t4],
        }
    }

    #[inline]
    const fn sum_limbs(&self, other: &Self) -> [u64; 5] {
        let (a, b) = (&self.n, &other.n);
        [
            a[0] + b[0],
            a[1] + b[1],
            a[2] + b[2],
            a[3] + b[3],
            a[4] + b[4],
        ]
    }

    #[inline]
    const fn difference_limbs(&self, other: &Self) -> [u64; 5] {
        let (a, b) = (&self.n, &other.n);
        [
            a[0] + (P4[0] - b[0]),
            a[1] + (P4[1] - b[1]),
            a[2] + (P4[2] - b[2]),
            a[3] + (P4[3] - b[3]),
            a[4] + (P4[4] - b[4]),
        ]
    }

    #[must_use]
    #[inline]
    pub const fn add(&self, other: &Self) -> Self {
        Self::weak(self.sum_limbs(other))
    }

    #[must_use]
    #[inline]
    pub const fn sub(&self, other: &Self) -> Self {
        Self::weak(self.difference_limbs(other))
    }

    #[inline]
    pub(crate) const fn add_unreduced(&self, other: &Self) -> Unreduced {
        Unreduced(Self {
            n: self.sum_limbs(other),
        })
    }

    #[inline]
    pub(crate) const fn sub_unreduced(&self, other: &Self) -> Unreduced {
        Unreduced(Self {
            n: self.difference_limbs(other),
        })
    }

    #[must_use]
    #[inline]
    pub const fn double(&self) -> Self {
        self.add(self)
    }

    #[must_use]
    #[inline]
    pub const fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    #[inline]
    pub(crate) const fn mul_small(&self, k: u16) -> Self {
        assert!(k < 1 << 12, "k is below 2^12");
        let (a, k) = (&self.n, k as u64);
        Self::weak([a[0] * k, a[1] * k, a[2] * k, a[3] * k, a[4] * k])
    }

    #[must_use]
    #[cfg_attr(target_pointer_width = "64", inline)]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "a column's low word, folded by R; the rest carries on"
    )]
    pub const fn mul(&self, other: &Self) -> Self {
        let [a0, a1, a2, a3, a4] = self.n;
        let [b0, b1, b2, b3, b4] = other.n;
        let mut d = wide(a0, b3) + wide(a1, b2) + wide(a2, b1) + wide(a3, b0);
        let mut c = wide(a4, b4);
        d += wide(R, c as u64);
        c >>= 64;
        let t3 = low(d);
        d >>= 52;
        d += wide(a0, b4) + wide(a1, b3) + wide(a2, b2) + wide(a3, b1) + wide(a4, b0);
        d += wide(R << 12, c as u64);
        let mut t4 = low(d);
        d >>= 52;
        let tx = t4 >> 48;
        t4 &= M48;
        c = wide(a0, b0);
        d += wide(a1, b4) + wide(a2, b3) + wide(a3, b2) + wide(a4, b1);
        let u0 = (low(d) << 4) | tx;
        d >>= 52;
        c += wide(u0, C);
        let r0 = low(c);
        c >>= 52;
        c += wide(a0, b1) + wide(a1, b0);
        d += wide(a2, b4) + wide(a3, b3) + wide(a4, b2);
        c += wide(low(d), R);
        d >>= 52;
        let r1 = low(c);
        c >>= 52;
        c += wide(a0, b2) + wide(a1, b1) + wide(a2, b0);
        d += wide(a3, b4) + wide(a4, b3);
        c += wide(R, d as u64);
        d >>= 64;
        let r2 = low(c);
        c >>= 52;
        c += wide(R << 12, d as u64) + t3 as u128;
        let r3 = low(c);
        c >>= 52;
        c += t4 as u128;
        Self {
            n: [r0, r1, r2, r3, c as u64],
        }
    }

    #[must_use]
    #[cfg_attr(target_pointer_width = "64", inline)]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "a column's low word, folded by R; the rest carries on"
    )]
    pub const fn square(&self) -> Self {
        let [a0, a1, a2, a3, mut a4] = self.n;
        let mut d = wide(a0 * 2, a3) + wide(a1 * 2, a2);
        let mut c = wide(a4, a4);
        d += wide(R, c as u64);
        c >>= 64;
        let t3 = low(d);
        d >>= 52;
        a4 *= 2;
        d += wide(a0, a4) + wide(a1 * 2, a3) + wide(a2, a2);
        d += wide(R << 12, c as u64);
        let mut t4 = low(d);
        d >>= 52;
        let tx = t4 >> 48;
        t4 &= M48;
        c = wide(a0, a0);
        d += wide(a1, a4) + wide(a2 * 2, a3);
        let u0 = (low(d) << 4) | tx;
        d >>= 52;
        c += wide(u0, C);
        let r0 = low(c);
        c >>= 52;
        let a0 = a0 * 2;
        c += wide(a0, a1);
        d += wide(a2, a4) + wide(a3, a3);
        c += wide(low(d), R);
        d >>= 52;
        let r1 = low(c);
        c >>= 52;
        c += wide(a0, a2) + wide(a1, a1);
        d += wide(a3, a4);
        c += wide(R, d as u64);
        d >>= 64;
        let r2 = low(c);
        c >>= 52;
        c += wide(R << 12, d as u64) + t3 as u128;
        let r3 = low(c);
        c >>= 52;
        c += t4 as u128;
        Self {
            n: [r0, r1, r2, r3, c as u64],
        }
    }

    const fn square_times(&self, k: u32) -> Self {
        let mut out = *self;
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `k`, a constant of each call.
        while i < k {
            out = out.square();
            i += 1;
        }
        out
    }

    #[inline(never)]
    const fn square_times_mul(&self, k: u32, other: &Self) -> Self {
        self.square_times(k).mul(other)
    }

    const fn chain_223(&self) -> (Self, Self, Self) {
        let x2 = self.square_times_mul(1, self);
        let x3 = x2.square_times_mul(1, self);
        let x6 = x3.square_times_mul(3, &x3);
        let x9 = x6.square_times_mul(3, &x3);
        let x11 = x9.square_times_mul(2, &x2);
        let x22 = x11.square_times_mul(11, &x11);
        let x44 = x22.square_times_mul(22, &x22);
        let x88 = x44.square_times_mul(44, &x44);
        let x176 = x88.square_times_mul(88, &x88);
        let x220 = x176.square_times_mul(44, &x44);
        let x223 = x220.square_times_mul(3, &x3);
        (x223, x22, x2)
    }

    #[must_use]
    pub fn invert(&self) -> Self {
        Self::from_u64_limbs(&crate::field::P_MODULUS.invert(&self.to_canonical()))
    }

    pub(crate) const fn invert_vartime(&self) -> Self {
        let (x223, x22, x2) = self.chain_223();
        x223.square_times_mul(23, &x22)
            .square_times_mul(5, self)
            .square_times_mul(3, &x2)
            .square_times_mul(2, self)
    }

    #[must_use]
    pub(crate) const fn sqrt_candidate(&self) -> Self {
        let (x223, x22, x2) = self.chain_223();
        x223.square_times_mul(23, &x22)
            .square_times_mul(6, &x2)
            .square_times(2)
    }

    #[must_use]
    pub fn is_zero(&self) -> Choice {
        let t = self.normalize().n;
        Choice::from_eq(t[0] | t[1] | t[2] | t[3] | t[4], 0)
    }

    #[must_use]
    pub fn ct_eq(&self, other: &Self) -> Choice {
        self.sub(other).is_zero()
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `eq_vartimeB` proves every index in range"
    )]
    pub(crate) const fn eq_vartime(&self, other: &Self) -> bool {
        let t = Self::weak(self.difference_limbs(other)).n;
        let (mut zero, mut modulus) = (true, true);
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `5`.
        while i < 5 {
            zero &= t[i] == 0;
            modulus &= t[i] == P[i];
            i += 1;
        }
        zero || modulus
    }

    #[must_use]
    pub fn is_odd(&self) -> Choice {
        Choice::from_bit(self.normalize().n[0] & 1)
    }

    #[must_use]
    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `selectB` proves every index in range"
    )]
    pub const fn select(a: &Self, b: &Self, condition: Choice) -> Self {
        let mask = condition.mask();
        let mut n = [0u64; 5];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `5`.
        while i < 5 {
            n[i] = a.n[i] ^ (mask & (a.n[i] ^ b.n[i]));
            i += 1;
        }
        Self { n }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Unreduced(FieldElement);

impl Unreduced {
    #[inline]
    pub(crate) const fn mul(&self, other: &FieldElement) -> FieldElement {
        self.0.mul(other)
    }

    #[inline]
    pub(crate) const fn mul_unreduced(&self, other: &Self) -> FieldElement {
        self.0.mul(&other.0)
    }
}
