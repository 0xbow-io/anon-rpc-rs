use ecc_field::Choice;

use super::{FIELD_BYTES, FieldElement};

pub(super) type Limb = u32;
pub(super) const LIMBS: usize = 10;

const MASK26: u32 = (1 << 26) - 1;
const MASK25: u32 = (1 << 25) - 1;

const WIDTHS: [u32; LIMBS] = [26, 25, 26, 25, 26, 25, 26, 25, 26, 25];

const CARRY_ORDER: [usize; 9] = [0, 1, 2, 3, 4, 5, 6, 7, 8];

const TWO_P: [u32; LIMBS] = [
    2 * (MASK26 - 18),
    2 * MASK25,
    2 * MASK26,
    2 * MASK25,
    2 * MASK26,
    2 * MASK25,
    2 * MASK26,
    2 * MASK25,
    2 * MASK26,
    2 * MASK25,
];

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `load4_spec` proves every index in range"
)]
const fn load4(bytes: &[u8; FIELD_BYTES], at: usize) -> u32 {
    u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

const fn product(a: u32, b: u32) -> u64 {
    a as u64 * b as u64
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "the low word of a column sum, which the carry masks"
)]
const fn low(x: u64) -> u32 {
    x as u32
}

#[expect(clippy::cast_possible_truncation, reason = "one octet of a word")]
const fn octet(word: u64, index: usize) -> u8 {
    (word >> (8 * index)) as u8
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `mask_spec` proves every index in range"
)]
const fn mask(i: usize) -> u32 {
    (1 << WIDTHS[i]) - 1
}

impl FieldElement {
    pub const ZERO: Self = Self([0; LIMBS]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

    #[must_use]
    pub const fn from_bytes(bytes: &[u8; FIELD_BYTES]) -> Self {
        Self([
            load4(bytes, 0) & MASK26,
            (load4(bytes, 3) >> 2) & MASK25,
            (load4(bytes, 6) >> 3) & MASK26,
            (load4(bytes, 9) >> 5) & MASK25,
            (load4(bytes, 12) >> 6) & MASK26,
            load4(bytes, 16) & MASK25,
            (load4(bytes, 19) >> 1) & MASK26,
            (load4(bytes, 22) >> 3) & MASK25,
            (load4(bytes, 25) >> 4) & MASK26,
            (load4(bytes, 28) >> 6) & MASK25,
        ])
    }

    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_to_bytes_spec` proves every index in range"
    )]
    pub const fn to_bytes(&self) -> [u8; FIELD_BYTES] {
        let mut h = self.0;
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            let carry = h[i] >> WIDTHS[i];
            h[i] &= mask(i);
            if i == LIMBS - 1 {
                h[0] += 19 * carry;
            } else {
                h[i + 1] += carry;
            }
            i += 1;
        }
        h[1] += h[0] >> 26;
        h[0] &= MASK26;
        let mut q = (h[0] + 19) >> 26;
        let mut i = 1;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            q = (h[i] + q) >> WIDTHS[i];
            i += 1;
        }
        h[0] += 19 * q;
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS - 1`.
        while i < LIMBS - 1 {
            h[i + 1] += h[i] >> WIDTHS[i];
            h[i] &= mask(i);
            i += 1;
        }
        h[LIMBS - 1] &= MASK25;
        let h = [
            h[0] as u64,
            h[1] as u64,
            h[2] as u64,
            h[3] as u64,
            h[4] as u64,
            h[5] as u64,
            h[6] as u64,
            h[7] as u64,
            h[8] as u64,
            h[9] as u64,
        ];
        let words = [
            h[0] | (h[1] << 26) | (h[2] << 51),
            (h[2] >> 13) | (h[3] << 13) | (h[4] << 38),
            h[5] | (h[6] << 25) | (h[7] << 51),
            (h[7] >> 13) | (h[8] << 12) | (h[9] << 38),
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
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `carry_spec25` proves every index in range"
    )]
    const fn carry(z: &[u64; LIMBS]) -> Self {
        let mut z = *z;
        let mut step = 0;
        // Bound: `step` rises by one each pass and stops at `CARRY_ORDER.len()`.
        while step < CARRY_ORDER.len() {
            let i = CARRY_ORDER[step];
            z[i + 1] += z[i] >> WIDTHS[i];
            z[i] &= mask(i) as u64;
            step += 1;
        }
        z[0] += 19 * (z[LIMBS - 1] >> 25);
        z[LIMBS - 1] &= MASK25 as u64;
        z[1] += z[0] >> 26;
        z[0] &= MASK26 as u64;
        Self([
            low(z[0]),
            low(z[1]),
            low(z[2]),
            low(z[3]),
            low(z[4]),
            low(z[5]),
            low(z[6]),
            low(z[7]),
            low(z[8]),
            low(z[9]),
        ])
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `reduce_spec` proves every index in range"
    )]
    const fn reduce(l: &[u32; LIMBS]) -> Self {
        let mut r = [0u32; LIMBS];
        r[0] = (l[0] & MASK26) + 19 * (l[LIMBS - 1] >> 25);
        let mut i = 1;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            r[i] = (l[i] & mask(i)) + (l[i - 1] >> WIDTHS[i - 1]);
            i += 1;
        }
        Self(r)
    }

    #[must_use]
    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_add_spec` proves every index in range"
    )]
    pub const fn add(&self, other: &Self) -> Self {
        let mut out = [0u32; LIMBS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            out[i] = self.0[i] + other.0[i];
            i += 1;
        }
        Self::reduce(&out)
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_add_uncarried_spec` proves every index in range"
    )]
    pub(super) const fn add_uncarried(&self, other: &Self) -> Self {
        let mut out = [0u32; LIMBS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            out[i] = self.0[i] + other.0[i];
            i += 1;
        }
        Self(out)
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_sub_uncarried_spec` proves every index in range"
    )]
    pub(super) const fn sub_uncarried(&self, other: &Self) -> Self {
        let mut out = [0u32; LIMBS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            out[i] = self.0[i] + TWO_P[i] - other.0[i];
            i += 1;
        }
        Self(out)
    }

    #[must_use]
    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_sub_spec` proves every index in range"
    )]
    pub const fn sub(&self, other: &Self) -> Self {
        let mut out = [0u32; LIMBS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            out[i] = self.0[i] + TWO_P[i] - other.0[i];
            i += 1;
        }
        Self::reduce(&out)
    }

    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "ten column sums of ten products each, written out as the schedule reads"
    )]
    #[inline]
    pub const fn mul(&self, other: &Self) -> Self {
        let [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] = self.0;
        let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = other.0;
        let (a1_2, a3_2, a5_2, a7_2, a9_2) = (2 * a1, 2 * a3, 2 * a5, 2 * a7, 2 * a9);
        let (b1_19, b2_19, b3_19, b4_19, b5_19) = (19 * b1, 19 * b2, 19 * b3, 19 * b4, 19 * b5);
        let (b6_19, b7_19, b8_19, b9_19) = (19 * b6, 19 * b7, 19 * b8, 19 * b9);
        Self::carry(&[
            product(a0, b0)
                + product(a1_2, b9_19)
                + product(a2, b8_19)
                + product(a3_2, b7_19)
                + product(a4, b6_19)
                + product(a5_2, b5_19)
                + product(a6, b4_19)
                + product(a7_2, b3_19)
                + product(a8, b2_19)
                + product(a9_2, b1_19),
            product(a0, b1)
                + product(a1, b0)
                + product(a2, b9_19)
                + product(a3, b8_19)
                + product(a4, b7_19)
                + product(a5, b6_19)
                + product(a6, b5_19)
                + product(a7, b4_19)
                + product(a8, b3_19)
                + product(a9, b2_19),
            product(a0, b2)
                + product(a1_2, b1)
                + product(a2, b0)
                + product(a3_2, b9_19)
                + product(a4, b8_19)
                + product(a5_2, b7_19)
                + product(a6, b6_19)
                + product(a7_2, b5_19)
                + product(a8, b4_19)
                + product(a9_2, b3_19),
            product(a0, b3)
                + product(a1, b2)
                + product(a2, b1)
                + product(a3, b0)
                + product(a4, b9_19)
                + product(a5, b8_19)
                + product(a6, b7_19)
                + product(a7, b6_19)
                + product(a8, b5_19)
                + product(a9, b4_19),
            product(a0, b4)
                + product(a1_2, b3)
                + product(a2, b2)
                + product(a3_2, b1)
                + product(a4, b0)
                + product(a5_2, b9_19)
                + product(a6, b8_19)
                + product(a7_2, b7_19)
                + product(a8, b6_19)
                + product(a9_2, b5_19),
            product(a0, b5)
                + product(a1, b4)
                + product(a2, b3)
                + product(a3, b2)
                + product(a4, b1)
                + product(a5, b0)
                + product(a6, b9_19)
                + product(a7, b8_19)
                + product(a8, b7_19)
                + product(a9, b6_19),
            product(a0, b6)
                + product(a1_2, b5)
                + product(a2, b4)
                + product(a3_2, b3)
                + product(a4, b2)
                + product(a5_2, b1)
                + product(a6, b0)
                + product(a7_2, b9_19)
                + product(a8, b8_19)
                + product(a9_2, b7_19),
            product(a0, b7)
                + product(a1, b6)
                + product(a2, b5)
                + product(a3, b4)
                + product(a4, b3)
                + product(a5, b2)
                + product(a6, b1)
                + product(a7, b0)
                + product(a8, b9_19)
                + product(a9, b8_19),
            product(a0, b8)
                + product(a1_2, b7)
                + product(a2, b6)
                + product(a3_2, b5)
                + product(a4, b4)
                + product(a5_2, b3)
                + product(a6, b2)
                + product(a7_2, b1)
                + product(a8, b0)
                + product(a9_2, b9_19),
            product(a0, b9)
                + product(a1, b8)
                + product(a2, b7)
                + product(a3, b6)
                + product(a4, b5)
                + product(a5, b4)
                + product(a6, b3)
                + product(a7, b2)
                + product(a8, b1)
                + product(a9, b0),
        ])
    }

    #[must_use]
    #[inline]
    pub const fn square(&self) -> Self {
        let [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] = self.0;
        let (a0_2, a1_2, a2_2, a3_2, a4_2) = (2 * a0, 2 * a1, 2 * a2, 2 * a3, 2 * a4);
        let (a5_2, a6_2, a7_2, a8_2, a9_2) = (2 * a5, 2 * a6, 2 * a7, 2 * a8, 2 * a9);
        let (a5_19, a6_19, a7_19, a8_19, a9_19) = (19 * a5, 19 * a6, 19 * a7, 19 * a8, 19 * a9);
        let (a7_38, a9_38) = (38 * a7, 38 * a9);
        Self::carry(&[
            product(a0, a0)
                + product(a1_2, a9_38)
                + product(a2_2, a8_19)
                + product(a3_2, a7_38)
                + product(a4_2, a6_19)
                + product(a5_2, a5_19),
            product(a0_2, a1)
                + product(a2_2, a9_19)
                + product(a3_2, a8_19)
                + product(a4_2, a7_19)
                + product(a5_2, a6_19),
            product(a0_2, a2)
                + product(a1_2, a1)
                + product(a3_2, a9_38)
                + product(a4_2, a8_19)
                + product(a5_2, a7_38)
                + product(a6, a6_19),
            product(a0_2, a3)
                + product(a1_2, a2)
                + product(a4_2, a9_19)
                + product(a5_2, a8_19)
                + product(a6_2, a7_19),
            product(a0_2, a4)
                + product(a1_2, a3_2)
                + product(a2, a2)
                + product(a5_2, a9_38)
                + product(a6_2, a8_19)
                + product(a7_2, a7_19),
            product(a0_2, a5)
                + product(a1_2, a4)
                + product(a2_2, a3)
                + product(a6_2, a9_19)
                + product(a7_2, a8_19),
            product(a0_2, a6)
                + product(a1_2, a5_2)
                + product(a2_2, a4)
                + product(a3_2, a3)
                + product(a7_2, a9_38)
                + product(a8, a8_19),
            product(a0_2, a7)
                + product(a1_2, a6)
                + product(a2_2, a5)
                + product(a3_2, a4)
                + product(a8_2, a9_19),
            product(a0_2, a8)
                + product(a1_2, a7_2)
                + product(a2_2, a6)
                + product(a3_2, a5_2)
                + product(a4, a4)
                + product(a9_2, a9_19),
            product(a0_2, a9)
                + product(a1_2, a8)
                + product(a2_2, a7)
                + product(a3_2, a6)
                + product(a4_2, a5),
        ])
    }

    #[must_use]
    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_mul_a24_spec` proves every index in range"
    )]
    pub const fn mul_a24(&self) -> Self {
        let mut z = [0u64; LIMBS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            z[i] = product(self.0[i], 121_665);
            i += 1;
        }
        Self::carry(&z)
    }

    #[expect(clippy::cast_possible_truncation, reason = "a limb of at most 26 bits")]
    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_from_words_spec` proves every index in range"
    )]
    pub(crate) const fn from_words(words: &[u64; super::WORDS]) -> Self {
        let mut limbs = [0u32; LIMBS];
        let mut offset = 0;
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            limbs[i] = super::bits(words, offset, WIDTHS[i] as usize) as u32;
            offset += WIDTHS[i] as usize;
            i += 1;
        }
        Self(limbs)
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "a mask of all ones or zeros"
    )]
    #[must_use]
    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_select_spec` proves every index in range"
    )]
    pub const fn select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mask = choice.mask() as u32;
        let mut out = [0u32; LIMBS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `LIMBS`.
        while i < LIMBS {
            out[i] = a.0[i] ^ (mask & (a.0[i] ^ b.0[i]));
            i += 1;
        }
        Self(out)
    }

    #[expect(clippy::cast_possible_truncation, reason = "a bit")]
    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_swap_spec` proves every index in range"
    )]
    #[doc(hidden)]
    pub const fn swap(a: &mut Self, b: &mut Self, bit: u64) {
        let mask = (bit as u32).wrapping_neg();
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
