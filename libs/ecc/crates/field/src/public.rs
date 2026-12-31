use crate::limbs::{adc, lt_mask, mac, sub};
use crate::modulus::{Modulus, double_mod, low_words, neg_inverse_word};
use crate::mont::reduce_once;
use crate::safegcd::modulus_four_words;

pub const MAX_PUBLIC_LIMBS: usize = 128;

const WORD_BITS: usize = 64;

const R2_SQUARINGS: usize = 5;

impl<const N: usize> Modulus<N> {
    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `new_public_spec` proves every index in range"
    )]
    pub fn new_public(p: &[u64; N]) -> Option<Self> {
        assert!(
            N >= 1 && N <= MAX_PUBLIC_LIMBS,
            "a run-time modulus has 1 to MAX_PUBLIC_LIMBS limbs"
        );
        let bits = bit_length(p);
        if p[0] & 1 == 0 || bits < 2 {
            return None;
        }
        let mut two = [0u64; N];
        two[0] = 2;
        let (p_minus_2, borrow) = sub(p, &two);
        assert!(
            borrow == 0,
            "an odd modulus of two bits or more is at least 3"
        );
        let mut out = Self {
            p: *p,
            inv: neg_inverse_word(p[0]),
            one: [0; N],
            r2: [0; N],
            p_minus_2,
            safegcd: modulus_four_words(&low_words(p)),
        };
        let mut start = [0u64; N];
        start[(bits - 1) / WORD_BITS] = 1 << ((bits - 1) % WORD_BITS);
        out.one = doubled(&start, bits - 1, WORD_BITS * N, p);
        let r_two_n = doubled(&out.one, 0, 2 * N, p);
        out.r2 = squared(&r_two_n, &out);
        Some(out)
    }

    #[must_use]
    pub fn pow_public(&self, base: &[u64; N], exponent: &[u64; N]) -> Option<[u64; N]> {
        if lt_mask(base, &self.p) == 0 {
            return None;
        }
        let mut unit = [0u64; N];
        unit[0] = 1;
        let bits = bit_length(exponent);
        if bits == 0 {
            return Some(unit);
        }
        let montgomery = mul(base, &self.r2, self);
        let power = pow_bits(&montgomery, exponent, bits, self);
        Some(mul(&power, &unit, self))
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `bit_length_spec` proves every index in range"
)]
pub(crate) fn bit_length<const N: usize>(value: &[u64; N]) -> usize {
    let mut top = N;
    // Bound: `top` falls by one each pass and stops at 0.
    while top > 0 && value[top - 1] == 0 {
        top -= 1;
    }
    if top == 0 {
        return 0;
    }
    let word = value[top - 1];
    let mut bits = 0;
    // Bound: `bits` rises by one each pass and stops at `WORD_BITS`.
    while bits < WORD_BITS && word >> bits != 0 {
        bits += 1;
    }
    WORD_BITS * (top - 1) + bits
}

pub(crate) fn doubled<const N: usize>(
    value: &[u64; N],
    from: usize,
    to: usize,
    p: &[u64; N],
) -> [u64; N] {
    let mut acc = *value;
    let mut step = from;
    // Bound: `step` rises by one each pass and stops at `to`, at most `WORD_BITS * N`.
    while step < to {
        acc = double_mod(&acc, p);
        step += 1;
    }
    acc
}

fn squared<const N: usize>(value: &[u64; N], m: &Modulus<N>) -> [u64; N] {
    let mut acc = *value;
    let mut round = 0;
    // Bound: `round` rises by one each pass and stops at `R2_SQUARINGS`.
    while round < R2_SQUARINGS {
        acc = mul(&acc, &acc, m);
        round += 1;
    }
    acc
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `pow_bits_loop_spec` proves every index in range"
)]
fn pow_bits<const N: usize>(
    base: &[u64; N],
    exponent: &[u64; N],
    bits: usize,
    m: &Modulus<N>,
) -> [u64; N] {
    assert!(
        bits >= 1 && bits <= WORD_BITS * N,
        "the exponent has `bits` bits"
    );
    let mut acc = *base;
    let mut bit = bits - 1;
    // Bound: `bit` falls by one each pass and stops at 0.
    while bit > 0 {
        bit -= 1;
        acc = mul(&acc, &acc, m);
        if (exponent[bit / WORD_BITS] >> (bit % WORD_BITS)) & 1 == 1 {
            acc = mul(&acc, base, m);
        }
    }
    acc
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `public_mul_spec` proves every index in range"
)]
fn mul<const N: usize>(a: &[u64; N], b: &[u64; N], m: &Modulus<N>) -> [u64; N] {
    let (mut even, mut odd) = ([0u64; N], [0u64; N]);
    let mut top = 0u64;
    let mut round = 0;
    // Bound: `round` rises by two each pass and stops at `N`.
    while round + 1 < N {
        let digits = (b[round], b[round + 1]);
        top = if round % 4 == 0 {
            mul_round_pair(&even, &mut odd, top, a, digits, m)
        } else {
            mul_round_pair(&odd, &mut even, top, a, digits, m)
        };
        round += 2;
    }
    let t = if round % 4 == 2 { odd } else { even };
    if round < N {
        let mut out = [0u64; N];
        top = mul_round(&t, &mut out, top, a, b[round], m);
        return reduce_once(&out, top, &m.p);
    }
    reduce_once(&t, top, &m.p)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `public_mul_round_spec` proves every index in range"
)]
fn mul_round<const N: usize>(
    t: &[u64; N],
    out: &mut [u64; N],
    top: u64,
    a: &[u64; N],
    digit: u64,
    m: &Modulus<N>,
) -> u64 {
    let (low, mut product_carry) = mac(t[0], a[0], digit, 0);
    let multiple = low.wrapping_mul(m.inv);
    let (_, mut reduce_carry) = mac(low, multiple, m.p[0], 0);
    let mut limb = 1;
    // Bound: `limb` rises by one each pass and stops at `N`.
    while limb < N {
        let (sum, carry) = mac(t[limb], a[limb], digit, product_carry);
        let (reduced, carry2) = mac(sum, multiple, m.p[limb], reduce_carry);
        out[limb - 1] = reduced;
        product_carry = carry;
        reduce_carry = carry2;
        limb += 1;
    }
    let (sum, carry) = adc(top, product_carry, 0);
    let (last, carry2) = adc(sum, reduce_carry, 0);
    out[N - 1] = last;
    carry + carry2
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `public_mul_round_pair_spec` proves every index in range"
)]
fn mul_round_pair<const N: usize>(
    t: &[u64; N],
    out: &mut [u64; N],
    top: u64,
    a: &[u64; N],
    digits: (u64, u64),
    m: &Modulus<N>,
) -> u64 {
    assert!(N >= 2, "a round pair spans two limbs");
    let (first, second) = digits;
    let (low, mut c1) = mac(t[0], a[0], first, 0);
    let first_multiple = low.wrapping_mul(m.inv);
    let (_, mut c2) = mac(low, first_multiple, m.p[0], 0);
    let (sum, carry) = mac(t[1], a[1], first, c1);
    let (mid, carry2) = mac(sum, first_multiple, m.p[1], c2);
    c1 = carry;
    c2 = carry2;
    let (low, mut d1) = mac(mid, a[0], second, 0);
    let second_multiple = low.wrapping_mul(m.inv);
    let (_, mut d2) = mac(low, second_multiple, m.p[0], 0);
    let mut limb = 2;
    // Bound: `limb` rises by one each pass and stops at `N`.
    while limb < N {
        let (sum, carry) = mac(t[limb], a[limb], first, c1);
        let (mid, carry2) = mac(sum, first_multiple, m.p[limb], c2);
        c1 = carry;
        c2 = carry2;
        let (sum, carry) = mac(mid, a[limb - 1], second, d1);
        let (reduced, carry2) = mac(sum, second_multiple, m.p[limb - 1], d2);
        out[limb - 2] = reduced;
        d1 = carry;
        d2 = carry2;
        limb += 1;
    }
    let (sum, carry) = adc(top, c1, 0);
    let (mid, carry2) = adc(sum, c2, 0);
    let first_top = carry + carry2;
    let (sum, carry) = mac(mid, a[N - 1], second, d1);
    let (reduced, carry2) = mac(sum, second_multiple, m.p[N - 1], d2);
    out[N - 2] = reduced;
    let (sum, carry) = adc(first_top, carry, 0);
    let (last, carry2) = adc(sum, carry2, 0);
    out[N - 1] = last;
    carry + carry2
}
