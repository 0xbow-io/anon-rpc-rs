use crate::limbs::{add, mask_of_bit, select, sub};
use crate::safegcd::{ModulusFourWords, invert_four_words, modulus_four_words};

pub const MAX_LIMBS: usize = 64;

const NEWTON_STEPS: u32 = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Modulus<const N: usize> {
    pub(crate) p: [u64; N],
    pub(crate) inv: u64,
    pub(crate) one: [u64; N],
    pub(crate) r2: [u64; N],
    pub(crate) p_minus_2: [u64; N],
    pub(crate) safegcd: ModulusFourWords,
}

impl<const N: usize> Modulus<N> {
    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `new_spec` proves every index in range"
    )]
    pub const fn new(p: [u64; N]) -> Self {
        assert!(
            N >= 1 && N <= MAX_LIMBS,
            "a modulus has 1 to MAX_LIMBS limbs"
        );
        assert!(p[0] & 1 == 1, "Montgomery reduction needs an odd modulus");
        assert!(p[N - 1] != 0, "the modulus fills its top limb");
        let mut two = [0u64; N];
        two[0] = 2;
        let (p_minus_2, borrow) = sub(&p, &two);
        assert!(
            borrow == 0 && (N > 1 || p[0] > 2),
            "the modulus is at least 3"
        );
        Self {
            p,
            inv: neg_inverse_word(p[0]),
            one: power_of_two(&p, 64 * N),
            r2: power_of_two(&p, 128 * N),
            p_minus_2,
            safegcd: modulus_four_words(&low_words(&p)),
        }
    }

    #[must_use]
    pub const fn limbs(&self) -> &[u64; N] {
        &self.p
    }
}

impl Modulus<4> {
    #[must_use]
    pub fn invert(&self, value: &[u64; 4]) -> [u64; 4] {
        invert_four_words(value, &self.safegcd)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `low_words_spec` proves every index in range"
)]
pub(crate) const fn low_words<const N: usize, const W: usize>(value: &[u64; N]) -> [u64; W] {
    let mut out = [0u64; W];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N && i < W {
        out[i] = value[i];
        i += 1;
    }
    out
}

pub(crate) const fn neg_inverse_word(p0: u64) -> u64 {
    let mut x = p0;
    let mut step = 0;
    // Bound: `step` rises by one each pass and stops at `NEWTON_STEPS`.
    while step < NEWTON_STEPS {
        x = x.wrapping_mul(2u64.wrapping_sub(p0.wrapping_mul(x)));
        step += 1;
    }
    assert!(
        p0.wrapping_mul(x) == 1,
        "x is the inverse of p0 modulo 2^64"
    );
    x.wrapping_neg()
}

const fn power_of_two<const N: usize>(p: &[u64; N], exponent: usize) -> [u64; N] {
    let mut r = [0u64; N];
    r[0] = 1;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `exponent`, at most `128 * MAX_LIMBS`.
    while i < exponent {
        r = double_mod(&r, p);
        i += 1;
    }
    r
}

pub(crate) const fn double_mod<const N: usize>(a: &[u64; N], p: &[u64; N]) -> [u64; N] {
    let (doubled, carry) = add(a, a);
    let (reduced, borrow) = sub(&doubled, p);
    select(&doubled, &reduced, mask_of_bit(carry | (borrow ^ 1)))
}
