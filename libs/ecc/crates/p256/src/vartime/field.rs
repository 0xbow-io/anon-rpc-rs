//! The base field on public values, in the crate's Montgomery form (R = 2^256), reduced with
//! P-256's modulus shape: its low word is all ones, so the Montgomery factor of each round is the
//! accumulator's low word itself, and the modulus's second and third words fold into a shift.

pub(crate) const LIMBS: usize = 4;

pub(crate) type Limbs = [u64; LIMBS];

/// p = 2^256 - 2^224 + 2^192 + 2^96 - 1.
pub(crate) const P: Limbs = [
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_ffff,
    0x0000_0000_0000_0000,
    0xffff_ffff_0000_0001,
];

const P_TOP: u64 = P[3];

pub(crate) const ZERO: Limbs = [0; LIMBS];

/// R mod p, the Montgomery form of 1.
pub(crate) const ONE: Limbs = [
    0x0000_0000_0000_0001,
    0xffff_ffff_0000_0000,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_fffe,
];

/// R^2 mod p: a Montgomery product with it moves a canonical value into Montgomery form.
const R2: Limbs = [
    0x0000_0000_0000_0003,
    0xffff_fffb_ffff_ffff,
    0xffff_ffff_ffff_fffe,
    0x0000_0004_ffff_fffd,
];

const CANONICAL_ONE: Limbs = [1, 0, 0, 0];

const _: () = assert!(
    eq(&to_montgomery(&CANONICAL_ONE), &ONE),
    "R2 moves 1 to R mod p"
);
const _: () = assert!(
    eq(&from_montgomery(&ONE), &CANONICAL_ONE),
    "R mod p leaves as 1"
);

#[inline]
const fn add_carry(a: u64, b: u64, carry: bool) -> (u64, bool) {
    let (sum, first) = a.overflowing_add(b);
    let (sum, second) = sum.overflowing_add(carry as u64);
    (sum, first | second)
}

#[inline]
const fn sub_borrow(a: u64, b: u64, borrow: bool) -> (u64, bool) {
    let (difference, first) = a.overflowing_sub(b);
    let (difference, second) = difference.overflowing_sub(borrow as u64);
    (difference, first | second)
}

#[cfg(not(target_arch = "wasm32"))]
#[expect(
    clippy::cast_possible_truncation,
    reason = "the low and high words of a 128-bit product are its truncations"
)]
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
const fn wide_mul(a: u64, b: u64) -> (u64, u64) {
    let product = (a as u128) * (b as u128);
    (product as u64, (product >> 64) as u64)
}

/// wasm32 has no 64-by-64 product, and a 128-bit one is a call: four 32-bit products instead.
#[cfg(target_arch = "wasm32")]
#[inline]
const fn wide_mul(a: u64, b: u64) -> (u64, u64) {
    const LOW: u64 = 0xffff_ffff;
    let (a0, a1, b0, b1) = (a & LOW, a >> 32, b & LOW, b >> 32);
    let (p00, p01, p10, p11) = (a0 * b0, a0 * b1, a1 * b0, a1 * b1);
    let middle = (p00 >> 32) + (p01 & LOW) + (p10 & LOW);
    let low = (p00 & LOW) | (middle << 32);
    let high = p11 + (p01 >> 32) + (p10 >> 32) + (middle >> 32);
    (low, high)
}

/// `word * b` as five words, low first.
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
const fn row(word: u64, b: &Limbs) -> [u64; LIMBS + 1] {
    let (l0, h0) = wide_mul(word, b[0]);
    let (l1, h1) = wide_mul(word, b[1]);
    let (l2, h2) = wide_mul(word, b[2]);
    let (l3, h3) = wide_mul(word, b[3]);
    let (r1, carry) = add_carry(l1, h0, false);
    let (r2, carry) = add_carry(l2, h1, carry);
    let (r3, carry) = add_carry(l3, h2, carry);
    // The product is below 2^320, so the top word takes the carry without overflowing.
    let (r4, _) = add_carry(h3, 0, carry);
    [l0, r1, r2, r3, r4]
}

/// `value - p` when `value` (with `top` above it) is at least p, else `value`: the value is
/// below 2p, so one subtraction reduces it.
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
const fn reduce_once(value: &Limbs, top: bool) -> Limbs {
    let (r0, borrow) = sub_borrow(value[0], P[0], false);
    let (r1, borrow) = sub_borrow(value[1], P[1], borrow);
    let (r2, borrow) = sub_borrow(value[2], P[2], borrow);
    let (r3, borrow) = sub_borrow(value[3], P[3], borrow);
    // Public values: a plain choice, which compiles to conditional selects.
    if borrow && !top {
        *value
    } else {
        [r0, r1, r2, r3]
    }
}

/// `wide + (word * b) 2^(64 at)` for the row starting at word `at`, whose words above
/// `at + LIMBS` are still zero.
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
const fn add_row(low: &Limbs, word: u64, b: &Limbs) -> [u64; LIMBS + 1] {
    let next = row(word, b);
    let (w0, carry) = add_carry(low[0], next[0], false);
    let (w1, carry) = add_carry(low[1], next[1], carry);
    let (w2, carry) = add_carry(low[2], next[2], carry);
    let (w3, carry) = add_carry(low[3], next[3], carry);
    // The partial product is a word longer than the row, so the carry stops here.
    let (w4, _) = add_carry(next[4], 0, carry);
    [w0, w1, w2, w3, w4]
}

/// `a b` as eight words, low first: four rows, each added one word up.
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
const fn product(a: &Limbs, b: &Limbs) -> [u64; 2 * LIMBS] {
    let r0 = row(a[0], b);
    let r1 = add_row(&[r0[1], r0[2], r0[3], r0[4]], a[1], b);
    let r2 = add_row(&[r1[1], r1[2], r1[3], r1[4]], a[2], b);
    let r3 = add_row(&[r2[1], r2[2], r2[3], r2[4]], a[3], b);
    [r0[0], r1[0], r2[0], r3[0], r3[1], r3[2], r3[3], r3[4]]
}

/// `a^2` as eight words: the six cross products once, doubled, then the four squares.
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
const fn square_product(a: &Limbs) -> [u64; 2 * LIMBS] {
    let (l01, h01) = wide_mul(a[0], a[1]);
    let (l02, h02) = wide_mul(a[0], a[2]);
    let (l03, h03) = wide_mul(a[0], a[3]);
    let (l12, h12) = wide_mul(a[1], a[2]);
    let (l13, h13) = wide_mul(a[1], a[3]);
    let (l23, h23) = wide_mul(a[2], a[3]);
    let (c2, carry) = add_carry(l02, h01, false);
    let (c3, carry) = add_carry(l03, h02, carry);
    let (c4, _) = add_carry(h03, 0, carry);
    let (c3, carry) = add_carry(c3, l12, false);
    let (c4, carry) = add_carry(c4, l13, carry);
    let (c5, _) = add_carry(h13, 0, carry);
    let (c4, carry) = add_carry(c4, h12, false);
    let (c5, carry) = add_carry(c5, l23, carry);
    let (c6, _) = add_carry(h23, 0, carry);
    // The cross sum is below 2^383, so doubling it fits seven words.
    let doubled = [
        l01 << 1,
        (c2 << 1) | (l01 >> 63),
        (c3 << 1) | (c2 >> 63),
        (c4 << 1) | (c3 >> 63),
        (c5 << 1) | (c4 >> 63),
        (c6 << 1) | (c5 >> 63),
        c6 >> 63,
    ];
    let (d0, e0) = wide_mul(a[0], a[0]);
    let (d1, e1) = wide_mul(a[1], a[1]);
    let (d2, e2) = wide_mul(a[2], a[2]);
    let (d3, e3) = wide_mul(a[3], a[3]);
    let (x1, carry) = add_carry(doubled[0], e0, false);
    let (x2, carry) = add_carry(doubled[1], d1, carry);
    let (x3, carry) = add_carry(doubled[2], e1, carry);
    let (x4, carry) = add_carry(doubled[3], d2, carry);
    let (x5, carry) = add_carry(doubled[4], e2, carry);
    let (x6, carry) = add_carry(doubled[5], d3, carry);
    let (x7, _) = add_carry(doubled[6], e3, carry);
    [d0, x1, x2, x3, x4, x5, x6, x7]
}

/// Montgomery reduction of a product of two values below p: `wide R^-1 mod p`.
///
/// Four rounds fold the low half: with `m` the low word, `w + m p` clears it, and for P-256
/// `m p = m 2^256 - m 2^224 + m 2^192 + m 2^96 - m`, so the round adds `m 2^32` one word up and
/// `m p[3]` three words up, the window shifting down a word. The folded low half is at most p,
/// the high half is below p, and their sum takes one conditional subtraction.
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
const fn reduce(wide: &[u64; 2 * LIMBS]) -> Limbs {
    let mut low = [wide[0], wide[1], wide[2], wide[3]];
    let mut fold = 0;
    // Bound: `fold` rises by one each pass and stops at `LIMBS`.
    while fold < LIMBS {
        let m = low[0];
        let (top_low, top_high) = wide_mul(m, P_TOP);
        let (w0, carry) = add_carry(low[1], m << 32, false);
        let (w1, carry) = add_carry(low[2], m >> 32, carry);
        let (w2, carry) = add_carry(low[3], top_low, carry);
        // `top_high` is below p[3], so the carry can't overflow the word.
        let (w3, _) = add_carry(top_high, 0, carry);
        low = [w0, w1, w2, w3];
        fold += 1;
    }
    let (s0, carry) = add_carry(low[0], wide[4], false);
    let (s1, carry) = add_carry(low[1], wide[5], carry);
    let (s2, carry) = add_carry(low[2], wide[6], carry);
    let (s3, carry) = add_carry(low[3], wide[7], carry);
    reduce_once(&[s0, s1, s2, s3], carry)
}

/// `a b R^-1 mod p` for `a` and `b` below p.
#[must_use]
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
pub(crate) const fn mul(a: &Limbs, b: &Limbs) -> Limbs {
    reduce(&product(a, b))
}

/// `a^2 R^-1 mod p` for `a` below p.
#[must_use]
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
pub(crate) const fn square(a: &Limbs) -> Limbs {
    reduce(&square_product(a))
}

#[must_use]
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
pub(crate) const fn add(a: &Limbs, b: &Limbs) -> Limbs {
    let (s0, carry) = add_carry(a[0], b[0], false);
    let (s1, carry) = add_carry(a[1], b[1], carry);
    let (s2, carry) = add_carry(a[2], b[2], carry);
    let (s3, carry) = add_carry(a[3], b[3], carry);
    reduce_once(&[s0, s1, s2, s3], carry)
}

#[must_use]
#[expect(
    clippy::inline_always,
    reason = "a call per field operation costs a fifth of the operation; the point formulas inline them"
)]
#[inline(always)]
pub(crate) const fn sub(a: &Limbs, b: &Limbs) -> Limbs {
    let (d0, borrow) = sub_borrow(a[0], b[0], false);
    let (d1, borrow) = sub_borrow(a[1], b[1], borrow);
    let (d2, borrow) = sub_borrow(a[2], b[2], borrow);
    let (d3, borrow) = sub_borrow(a[3], b[3], borrow);
    if !borrow {
        return [d0, d1, d2, d3];
    }
    let (r0, carry) = add_carry(d0, P[0], false);
    let (r1, carry) = add_carry(d1, P[1], carry);
    let (r2, carry) = add_carry(d2, P[2], carry);
    let (r3, _) = add_carry(d3, P[3], carry);
    [r0, r1, r2, r3]
}

#[must_use]
pub(crate) const fn double(a: &Limbs) -> Limbs {
    add(a, a)
}

#[must_use]
pub(crate) const fn neg(a: &Limbs) -> Limbs {
    sub(&ZERO, a)
}

#[must_use]
pub(crate) const fn is_zero(a: &Limbs) -> bool {
    (a[0] | a[1] | a[2] | a[3]) == 0
}

#[must_use]
pub(crate) const fn eq(a: &Limbs, b: &Limbs) -> bool {
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]
}

/// True when the canonical value `a` is below p.
#[must_use]
pub(crate) const fn is_canonical(a: &Limbs) -> bool {
    let (_, borrow) = sub_borrow(a[0], P[0], false);
    let (_, borrow) = sub_borrow(a[1], P[1], borrow);
    let (_, borrow) = sub_borrow(a[2], P[2], borrow);
    let (_, borrow) = sub_borrow(a[3], P[3], borrow);
    borrow
}

/// The Montgomery form of a canonical value below p.
#[must_use]
pub(crate) const fn to_montgomery(a: &Limbs) -> Limbs {
    mul(a, &R2)
}

/// The canonical value of a Montgomery form.
#[must_use]
pub(crate) const fn from_montgomery(a: &Limbs) -> Limbs {
    mul(a, &CANONICAL_ONE)
}

/// `a^(p-2)`, the inverse of a nonzero `a`; only the compile-time table calls it.
#[must_use]
#[expect(
    clippy::indexing_slicing,
    reason = "`bit` is below 256, so `bit / 64` is below `LIMBS`"
)]
pub(crate) const fn invert(a: &Limbs) -> Limbs {
    let exponent = [P[0] - 2, P[1], P[2], P[3]];
    let mut acc = ONE;
    let mut bit = 4 * 64;
    // Bound: `bit` falls by one each pass and stops at 0.
    while bit > 0 {
        bit -= 1;
        acc = square(&acc);
        if (exponent[bit / 64] >> (bit % 64)) & 1 == 1 {
            acc = mul(&acc, a);
        }
    }
    acc
}
