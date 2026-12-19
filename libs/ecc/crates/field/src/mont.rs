use crate::limbs::{adc, add, mac, mask_of_bit, select, sub};
use crate::modulus::Modulus;
use crate::{mont4, mont6};

const UNROLLED: usize = if cfg!(target_arch = "wasm32") { 0 } else { 6 };

const UNROLLED_MUL: usize = if cfg!(target_pointer_width = "32") {
    0
} else {
    UNROLLED
};

const UNROLLED_FOUR: usize = if cfg!(target_arch = "wasm32") || cfg!(target_pointer_width = "32") {
    0
} else {
    4
};

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `resized_spec` proves every index in range"
)]
const fn resized<const N: usize, const M: usize>(value: &[u64; N]) -> [u64; M] {
    assert!(N == M, "a resize keeps the limb count");
    let mut out = [0u64; M];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `M`.
    while i < M {
        out[i] = value[i];
        i += 1;
    }
    out
}

const WINDOW_BITS: usize = 4;
const WINDOW_ENTRIES: usize = 1 << WINDOW_BITS;
const WINDOWS_PER_LIMB: usize = 64 / WINDOW_BITS;

#[inline]
pub(crate) const fn reduce_once<const N: usize>(t: &[u64; N], top: u64, p: &[u64; N]) -> [u64; N] {
    let (reduced, borrow) = sub(t, p);
    select(t, &reduced, mask_of_bit(top | (borrow ^ 1)))
}

#[inline]
pub(crate) const fn add_mod<const N: usize>(a: &[u64; N], b: &[u64; N], p: &[u64; N]) -> [u64; N] {
    let (sum, carry) = add(a, b);
    reduce_once(&sum, carry, p)
}

#[expect(
    clippy::inline_always,
    reason = "the modulus is a constant only inlined into the caller"
)]
#[inline(always)]
pub(crate) const fn sub_mod<const N: usize>(a: &[u64; N], b: &[u64; N], p: &[u64; N]) -> [u64; N] {
    if N == UNROLLED_FOUR {
        return resized(&mont4::sub(&resized(a), &resized(b), &resized(p)));
    }
    if N == UNROLLED {
        return resized(&mont6::sub(&resized(a), &resized(b), &resized(p)));
    }
    let (difference, borrow) = sub(a, b);
    let correction = select(&[0; N], p, mask_of_bit(borrow));
    add(&difference, &correction).0
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `mul_add_row_spec` proves every index in range"
)]
const fn mul_add_row<const N: usize>(t: &[u64; N], a: &[u64; N], digit: u64) -> ([u64; N], u64) {
    let mut out = *t;
    let mut carry = 0;
    let mut j = 0;
    // Bound: `j` rises by one each pass and stops at `N`.
    while j < N {
        (out[j], carry) = mac(t[j], a[j], digit, carry);
        j += 1;
    }
    (out, carry)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `reduce_row_spec` proves every index in range"
)]
const fn reduce_row<const N: usize>(t: &[u64; N], q: u64, p: &[u64; N]) -> ([u64; N], u64) {
    let mut out = *t;
    let (_, mut carry) = mac(t[0], q, p[0], 0);
    let mut j = 1;
    // Bound: `j` rises by one each pass and stops at `N`.
    while j < N {
        (out[j - 1], carry) = mac(t[j], q, p[j], carry);
        j += 1;
    }
    (out, carry)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `mul_round_spec` proves every index in range"
)]
const fn mul_round<const N: usize>(
    t: &[u64; N],
    top: u64,
    a: &[u64; N],
    digit: u64,
    m: &Modulus<N>,
) -> ([u64; N], u64) {
    let (t, carry) = mul_add_row(t, a, digit);
    let (top_low, top_high) = adc(top, carry, 0);
    let q = t[0].wrapping_mul(m.inv);
    let (mut t, carry) = reduce_row(&t, q, &m.p);
    let (last, carry) = adc(top_low, carry, 0);
    t[N - 1] = last;
    (t, top_high + carry)
}

#[expect(
    clippy::inline_always,
    reason = "the modulus is a constant only inlined into the caller"
)]
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `mul_spec` proves every index in range"
)]
pub(crate) const fn mul<const N: usize>(
    lhs: &[u64; N],
    rhs: &[u64; N],
    field: &Modulus<N>,
) -> [u64; N] {
    if N == UNROLLED_FOUR {
        let p = resized(&field.p);
        return resized(&mont4::mul(&resized(lhs), &resized(rhs), &p, field.inv));
    }
    if N == UNROLLED_MUL {
        let p = resized(&field.p);
        return resized(&mont6::mul(&resized(lhs), &resized(rhs), &p, field.inv));
    }
    let mut acc = [0u64; N];
    let mut top = 0u64;
    let mut round = 0;
    // Bound: `round` rises by one each pass and stops at `N`.
    while round < N {
        (acc, top) = mul_round(&acc, top, lhs, rhs[round], field);
        round += 1;
    }
    reduce_once(&acc, top, &field.p)
}

#[expect(
    clippy::inline_always,
    reason = "the modulus is a constant only inlined into the caller"
)]
#[inline(always)]
pub(crate) const fn square<const N: usize>(a: &[u64; N], field: &Modulus<N>) -> [u64; N] {
    if N == UNROLLED_FOUR {
        let p = resized(&field.p);
        return resized(&mont4::square(&resized(a), &p, field.inv));
    }
    if N == UNROLLED {
        let p = resized(&field.p);
        return resized(&mont6::square(&resized(a), &p, field.inv));
    }
    mul(a, a, field)
}

#[expect(
    clippy::inline_always,
    reason = "the modulus is a constant only inlined into the caller"
)]
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `pow_spec` proves every index in range"
)]
pub(crate) const fn pow<const N: usize>(
    base: &[u64; N],
    exponent: &[u64; N],
    m: &Modulus<N>,
) -> [u64; N] {
    let mut table = [m.one; WINDOW_ENTRIES];
    let mut entry = 1;
    // Bound: `entry` rises by one each pass and stops at `WINDOW_ENTRIES`.
    while entry < WINDOW_ENTRIES {
        table[entry] = mul(&table[entry - 1], base, m);
        entry += 1;
    }
    let mut acc = m.one;
    let mut window = N * WINDOWS_PER_LIMB;
    // Bound: `window` falls by one each pass and stops at 0.
    while window > 0 {
        window -= 1;
        let mut squaring = 0;
        // Bound: `squaring` rises by one each pass and stops at `WINDOW_BITS`.
        while squaring < WINDOW_BITS {
            acc = square(&acc, m);
            squaring += 1;
        }
        let shift = WINDOW_BITS * (window % WINDOWS_PER_LIMB);
        let digit = ((exponent[window / WINDOWS_PER_LIMB] >> shift) & 0xf) as usize;
        acc = mul(&acc, &table[digit], m);
    }
    acc
}
