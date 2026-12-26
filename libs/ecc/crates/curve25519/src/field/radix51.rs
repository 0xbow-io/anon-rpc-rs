use ecc_field::Choice;

use super::{FIELD_BYTES, FieldElement};

pub(super) type Limb = u64;
pub(super) const LIMBS: usize = 5;
const MASK: u64 = (1 << 51) - 1;

const TWO_P: [u64; LIMBS] = [2 * ((1 << 51) - 19), 2 * MASK, 2 * MASK, 2 * MASK, 2 * MASK];

const fn product(a: u64, b: u64) -> u128 {
    a as u128 * b as u128
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "the low word of a column sum, which the carry masks"
)]
const fn low(x: u128) -> u64 {
    x as u64
}

#[expect(clippy::cast_possible_truncation, reason = "one octet of a word")]
const fn octet(word: u64, index: usize) -> u8 {
    (word >> (8 * index)) as u8
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `load8_spec` proves every index in range"
)]
const fn load8(bytes: &[u8; FIELD_BYTES], at: usize) -> u64 {
    let mut value = 0u64;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `8`.
    while i < 8 {
        value |= (bytes[at + i] as u64) << (8 * i);
        i += 1;
    }
    value
}

impl FieldElement {
    pub const ZERO: Self = Self([0; LIMBS]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);

    #[must_use]
    pub const fn from_bytes(bytes: &[u8; FIELD_BYTES]) -> Self {
        Self([
            load8(bytes, 0) & MASK,
            (load8(bytes, 6) >> 3) & MASK,
            (load8(bytes, 12) >> 6) & MASK,
            (load8(bytes, 19) >> 1) & MASK,
            (load8(bytes, 24) >> 12) & MASK,
        ])
    }

    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_to_bytes_spec` proves every index in range"
    )]
    pub const fn to_bytes(&self) -> [u8; FIELD_BYTES] {
        let l = Self::weak_reduce(&self.0);
        let mut q = (l[0] + 19) >> 51;
        q = (l[1] + q) >> 51;
        q = (l[2] + q) >> 51;
        q = (l[3] + q) >> 51;
        q = (l[4] + q) >> 51;
        let mut r = l;
        r[0] += 19 * q;
        r[1] += r[0] >> 51;
        r[0] &= MASK;
        r[2] += r[1] >> 51;
        r[1] &= MASK;
        r[3] += r[2] >> 51;
        r[2] &= MASK;
        r[4] += r[3] >> 51;
        r[3] &= MASK;
        r[4] &= MASK;
        let words = [
            r[0] | (r[1] << 51),
            (r[1] >> 13) | (r[2] << 38),
            (r[2] >> 26) | (r[3] << 25),
            (r[3] >> 39) | (r[4] << 12),
        ];
        let mut out = [0u8; FIELD_BYTES];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
        while i < FIELD_BYTES {
            out[i] = octet(words[i / 8], i % 8);
            i += 1;
        }
        out
    }

    #[inline]
    const fn weak_reduce(l: &[u64; LIMBS]) -> [u64; LIMBS] {
        [
            (l[0] & MASK) + (l[4] >> 51) * 19,
            (l[1] & MASK) + (l[0] >> 51),
            (l[2] & MASK) + (l[1] >> 51),
            (l[3] & MASK) + (l[2] >> 51),
            (l[4] & MASK) + (l[3] >> 51),
        ]
    }

    #[inline]
    const fn carry(c: &[u128; LIMBS]) -> Self {
        let c1 = c[1] + (c[0] >> 51);
        let c2 = c[2] + (c1 >> 51);
        let c3 = c[3] + (c2 >> 51);
        let c4 = c[4] + (c3 >> 51);
        let r0 = (low(c[0]) & MASK) + 19 * low(c4 >> 51);
        let r1 = (low(c1) & MASK) + (r0 >> 51);
        Self([
            r0 & MASK,
            r1,
            low(c2) & MASK,
            low(c3) & MASK,
            low(c4) & MASK,
        ])
    }

    #[must_use]
    #[inline]
    pub const fn add(&self, other: &Self) -> Self {
        let (a, b) = (&self.0, &other.0);
        Self(Self::weak_reduce(&[
            a[0] + b[0],
            a[1] + b[1],
            a[2] + b[2],
            a[3] + b[3],
            a[4] + b[4],
        ]))
    }

    #[inline]
    pub(super) const fn add_uncarried(&self, other: &Self) -> Self {
        let (a, b) = (&self.0, &other.0);
        Self([
            a[0] + b[0],
            a[1] + b[1],
            a[2] + b[2],
            a[3] + b[3],
            a[4] + b[4],
        ])
    }

    #[inline]
    pub(super) const fn sub_uncarried(&self, other: &Self) -> Self {
        let (a, b) = (&self.0, &other.0);
        Self([
            a[0] + TWO_P[0] - b[0],
            a[1] + TWO_P[1] - b[1],
            a[2] + TWO_P[2] - b[2],
            a[3] + TWO_P[3] - b[3],
            a[4] + TWO_P[4] - b[4],
        ])
    }

    #[must_use]
    #[inline]
    pub const fn sub(&self, other: &Self) -> Self {
        let (a, b) = (&self.0, &other.0);
        Self(Self::weak_reduce(&[
            a[0] + TWO_P[0] - b[0],
            a[1] + TWO_P[1] - b[1],
            a[2] + TWO_P[2] - b[2],
            a[3] + TWO_P[3] - b[3],
            a[4] + TWO_P[4] - b[4],
        ]))
    }

    #[must_use]
    #[inline]
    pub const fn mul(&self, other: &Self) -> Self {
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = other.0;
        let (b1_19, b2_19, b3_19, b4_19) = (19 * b1, 19 * b2, 19 * b3, 19 * b4);
        Self::carry(&[
            product(a0, b0)
                + product(a4, b1_19)
                + product(a3, b2_19)
                + product(a2, b3_19)
                + product(a1, b4_19),
            product(a1, b0)
                + product(a0, b1)
                + product(a4, b2_19)
                + product(a3, b3_19)
                + product(a2, b4_19),
            product(a2, b0)
                + product(a1, b1)
                + product(a0, b2)
                + product(a4, b3_19)
                + product(a3, b4_19),
            product(a3, b0)
                + product(a2, b1)
                + product(a1, b2)
                + product(a0, b3)
                + product(a4, b4_19),
            product(a4, b0) + product(a3, b1) + product(a2, b2) + product(a1, b3) + product(a0, b4),
        ])
    }

    #[must_use]
    #[inline]
    pub const fn square(&self) -> Self {
        let [a0, a1, a2, a3, a4] = self.0;
        let (d0, d1, d2, d3) = (2 * a0, 2 * a1, 2 * a2, 2 * a3);
        let (a3_19, a4_19) = (19 * a3, 19 * a4);
        Self::carry(&[
            product(a0, a0) + product(d1, a4_19) + product(d2, a3_19),
            product(a3, a3_19) + product(d0, a1) + product(d2, a4_19),
            product(a1, a1) + product(d0, a2) + product(d3, a4_19),
            product(a4, a4_19) + product(d0, a3) + product(d1, a2),
            product(a2, a2) + product(d0, a4) + product(d1, a3),
        ])
    }

    #[must_use]
    #[inline]
    pub const fn mul_a24(&self) -> Self {
        let a = &self.0;
        Self::carry(&[
            product(a[0], 121_665),
            product(a[1], 121_665),
            product(a[2], 121_665),
            product(a[3], 121_665),
            product(a[4], 121_665),
        ])
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_from_words_spec` proves every index in range"
    )]
    pub(crate) const fn from_words(words: &[u64; super::WORDS]) -> Self {
        let mut limbs = [0u64; LIMBS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            limbs[i] = super::bits(words, 51 * i, 51);
            i += 1;
        }
        Self(limbs)
    }

    #[must_use]
    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_select_spec` proves every index in range"
    )]
    pub const fn select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mask = choice.mask();
        let mut out = [0u64; LIMBS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            out[i] = a.0[i] ^ (mask & (a.0[i] ^ b.0[i]));
            i += 1;
        }
        Self(out)
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_swap_spec` proves every index in range"
    )]
    #[doc(hidden)]
    pub const fn swap(a: &mut Self, b: &mut Self, bit: u64) {
        let mask = bit.wrapping_neg();
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            let t = mask & (a.0[i] ^ b.0[i]);
            a.0[i] ^= t;
            b.0[i] ^= t;
            i += 1;
        }
    }
}
