use crate::limbs::{adc, mac, sbb, sub};
use crate::modulus::neg_inverse_word;
use crate::public::{MAX_PUBLIC_LIMBS, bit_length, doubled};

pub const ROW_DIGITS: usize = 8;

const WORD_BITS: usize = 64;

const MAX_FIXES: usize = 2;

const REFINEMENTS: usize = 2;

const INVERSE_ROUNDS: usize = 3;

#[must_use]
pub fn pow_vartime<const N: usize, const W: usize>(
    p: &[u64; N],
    base: &[u64; N],
    exponent: &[u64; N],
) -> Option<[u64; N]> {
    assert!(
        N >= ROW_DIGITS && N.is_multiple_of(ROW_DIGITS) && N <= MAX_PUBLIC_LIMBS && W == 2 * N,
        "N is a multiple of ROW_DIGITS up to MAX_PUBLIC_LIMBS, and W is 2N"
    );
    if p[0] & 1 == 0 || bit_length(p) < 2 || !less(base, p) {
        return None;
    }
    let inv = neg_inverse_digits(&digits(p, 0));
    let bits = bit_length(exponent);
    let mut unit = [0u64; N];
    unit[0] = 1;
    if bits < 2 {
        return Some(if bits == 0 { unit } else { *base });
    }
    let montgomery = to_montgomery(base, p);
    let power = pow_bits::<N, W>(&montgomery, exponent, bits, p, &inv);
    let square = mont_square::<N, W>(&power, p, &inv);
    let last = if exponent[0] & 1 == 1 { base } else { &unit };
    Some(mont_mul::<N, W>(&square, last, p, &inv))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `pow_bits_spec` proves every index in range"
)]
fn pow_bits<const N: usize, const W: usize>(
    base: &[u64; N],
    exponent: &[u64; N],
    bits: usize,
    p: &[u64; N],
    inv: &[u64; ROW_DIGITS],
) -> [u64; N] {
    assert!(
        bits >= 2 && bits <= WORD_BITS * N,
        "the exponent has `bits` bits"
    );
    let mut acc = *base;
    let mut bit = bits - 1;
    // Bound: `bit` falls by one each pass and stops at 1.
    while bit > 1 {
        bit -= 1;
        acc = mont_square::<N, W>(&acc, p, inv);
        if (exponent[bit / WORD_BITS] >> (bit % WORD_BITS)) & 1 == 1 {
            acc = mont_mul::<N, W>(&acc, base, p, inv);
        }
    }
    acc
}

fn mont_mul<const N: usize, const W: usize>(
    a: &[u64; N],
    b: &[u64; N],
    p: &[u64; N],
    inv: &[u64; ROW_DIGITS],
) -> [u64; N] {
    let mut t = product::<N, W>(a, b);
    let top = reduce(&mut t, p, inv);
    finish(&t, top, p)
}

fn mont_square<const N: usize, const W: usize>(
    a: &[u64; N],
    p: &[u64; N],
    inv: &[u64; ROW_DIGITS],
) -> [u64; N] {
    let mut t = square::<N, W>(a);
    let top = reduce(&mut t, p, inv);
    finish(&t, top, p)
}

#[expect(
    clippy::inline_always,
    reason = "the column step stays in its row's loop"
)]
#[inline(always)]
fn step(
    acc: &[u64; ROW_DIGITS],
    w: u64,
    x: u64,
    d: &[u64; ROW_DIGITS],
) -> (u64, [u64; ROW_DIGITS]) {
    let (l0, h0) = mac(0, x, d[0], 0);
    let (l1, h1) = mac(0, x, d[1], 0);
    let (l2, h2) = mac(0, x, d[2], 0);
    let (l3, h3) = mac(0, x, d[3], 0);
    let (l4, h4) = mac(0, x, d[4], 0);
    let (l5, h5) = mac(0, x, d[5], 0);
    let (l6, h6) = mac(0, x, d[6], 0);
    let (l7, h7) = mac(0, x, d[7], 0);
    let (s0, c) = adc(acc[0], l0, 0);
    let (s1, c) = adc(acc[1], l1, c);
    let (s2, c) = adc(acc[2], l2, c);
    let (s3, c) = adc(acc[3], l3, c);
    let (s4, c) = adc(acc[4], l4, c);
    let (s5, c) = adc(acc[5], l5, c);
    let (s6, c) = adc(acc[6], l6, c);
    let (s7, s8) = adc(acc[7], l7, c);
    let (out, c) = adc(s0, w, 0);
    let (n0, c) = adc(s1, h0, c);
    let (n1, c) = adc(s2, h1, c);
    let (n2, c) = adc(s3, h2, c);
    let (n3, c) = adc(s4, h3, c);
    let (n4, c) = adc(s5, h4, c);
    let (n5, c) = adc(s6, h5, c);
    let (n6, c) = adc(s7, h6, c);
    (out, [n0, n1, n2, n3, n4, n5, n6, s8 + h7 + c])
}

#[expect(
    clippy::inline_always,
    reason = "each caller's row keeps its accumulator in registers"
)]
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `row_spec` proves every index in range"
)]
fn row<const N: usize, const W: usize>(
    t: &mut [u64; W],
    base: usize,
    x: &[u64; N],
    d: &[u64; ROW_DIGITS],
    from: usize,
    acc: [u64; ROW_DIGITS],
) -> [u64; ROW_DIGITS] {
    assert!(base + N <= W && from <= N, "the row's columns are in `t`");
    let mut acc = acc;
    let mut j = from;
    // Bound: `j` rises by one each pass and stops at `N`.
    while j < N {
        let (out, next) = step(&acc, t[base + j], x[j], d);
        t[base + j] = out;
        acc = next;
        j += 1;
    }
    acc
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `digits_spec` proves every index in range"
)]
fn digits<const M: usize>(v: &[u64; M], at: usize) -> [u64; ROW_DIGITS] {
    assert!(at + ROW_DIGITS <= M, "the digits are in `v`");
    [
        v[at],
        v[at + 1],
        v[at + 2],
        v[at + 3],
        v[at + 4],
        v[at + 5],
        v[at + 6],
        v[at + 7],
    ]
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `place_spec` proves every index in range"
)]
fn place<const W: usize>(t: &mut [u64; W], at: usize, acc: &[u64; ROW_DIGITS]) {
    assert!(at + ROW_DIGITS <= W, "the digits fit in `t`");
    let mut r = 0;
    // Bound: `r` rises by one each pass and stops at `ROW_DIGITS`.
    while r < ROW_DIGITS {
        t[at + r] = acc[r];
        r += 1;
    }
}

fn product<const N: usize, const W: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; W] {
    assert!(N.is_multiple_of(ROW_DIGITS) && W == 2 * N, "W is 2N");
    let mut t = [0u64; W];
    let mut i = 0;
    // Bound: `i` rises by `ROW_DIGITS` each pass and stops at `N`.
    while i < N {
        let acc = row(&mut t, i, a, &digits(b, i), 0, [0; ROW_DIGITS]);
        place(&mut t, i + N, &acc);
        i += ROW_DIGITS;
    }
    t
}

fn square<const N: usize, const W: usize>(a: &[u64; N]) -> [u64; W] {
    assert!(N.is_multiple_of(ROW_DIGITS) && W == 2 * N, "W is 2N");
    let mut t = [0u64; W];
    let mut i = 0;
    // Bound: `i` rises by `ROW_DIGITS` each pass and stops at `N`.
    while i < N {
        let d = digits(a, i);
        let acc = corner(&mut t, 2 * i, &d);
        let acc = row(&mut t, i, a, &d, i + ROW_DIGITS, acc);
        place(&mut t, i + N, &acc);
        i += ROW_DIGITS;
    }
    double_with_squares(&mut t, a);
    t
}

fn corner<const W: usize>(t: &mut [u64; W], at: usize, d: &[u64; ROW_DIGITS]) -> [u64; ROW_DIGITS] {
    assert!(at + ROW_DIGITS <= W, "the corner's columns are in `t`");
    let acc = [0; ROW_DIGITS];
    let acc = corner_step(t, at + 1, d[1], &[d[0], 0, 0, 0, 0, 0, 0, 0], acc);
    let acc = corner_step(t, at + 2, d[2], &[d[0], d[1], 0, 0, 0, 0, 0, 0], acc);
    let acc = corner_step(t, at + 3, d[3], &[d[0], d[1], d[2], 0, 0, 0, 0, 0], acc);
    let acc = corner_step(t, at + 4, d[4], &[d[0], d[1], d[2], d[3], 0, 0, 0, 0], acc);
    let acc = corner_step(
        t,
        at + 5,
        d[5],
        &[d[0], d[1], d[2], d[3], d[4], 0, 0, 0],
        acc,
    );
    let acc = corner_step(
        t,
        at + 6,
        d[6],
        &[d[0], d[1], d[2], d[3], d[4], d[5], 0, 0],
        acc,
    );
    corner_step(
        t,
        at + 7,
        d[7],
        &[d[0], d[1], d[2], d[3], d[4], d[5], d[6], 0],
        acc,
    )
}

#[expect(
    clippy::inline_always,
    reason = "the zero digits fold away only when inlined"
)]
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `corner_step_spec` proves every index in range"
)]
fn corner_step<const W: usize>(
    t: &mut [u64; W],
    at: usize,
    x: u64,
    d: &[u64; ROW_DIGITS],
    acc: [u64; ROW_DIGITS],
) -> [u64; ROW_DIGITS] {
    let (out, next) = step(&acc, t[at], x, d);
    t[at] = out;
    next
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `double_with_squares_spec` proves every index in range"
)]
fn double_with_squares<const N: usize, const W: usize>(t: &mut [u64; W], a: &[u64; N]) {
    assert!(W == 2 * N, "W is 2N");
    let mut shifted = 0;
    let mut carry = 0;
    let mut k = 0;
    // Bound: `k` rises by one each pass and stops at `N`.
    while k < N {
        let (low, high) = mac(0, a[k], a[k], 0);
        let (x0, x1) = (t[2 * k], t[2 * k + 1]);
        (t[2 * k], carry) = adc((x0 << 1) | shifted, low, carry);
        (t[2 * k + 1], carry) = adc((x1 << 1) | (x0 >> 63), high, carry);
        shifted = x1 >> 63;
        k += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `reduce_spec` proves every index in range"
)]
fn reduce<const N: usize, const W: usize>(
    t: &mut [u64; W],
    p: &[u64; N],
    inv: &[u64; ROW_DIGITS],
) -> u64 {
    assert!(N.is_multiple_of(ROW_DIGITS) && W == 2 * N, "W is 2N");
    let mut carry = 0;
    let mut block = 0;
    // Bound: `block` rises by `ROW_DIGITS` each pass and stops at `N`.
    while block < N {
        let multiple = low_product(&digits(t, block), inv);
        let acc = row(t, block, p, &multiple, 0, [0; ROW_DIGITS]);
        let mut word = 0;
        // Bound: `word` rises by one each pass and stops at `ROW_DIGITS`.
        while word < ROW_DIGITS {
            (t[block + N + word], carry) = adc(t[block + N + word], acc[word], carry);
            word += 1;
        }
        block += ROW_DIGITS;
    }
    carry
}

fn low_product(x: &[u64; ROW_DIGITS], y: &[u64; ROW_DIGITS]) -> [u64; ROW_DIGITS] {
    let acc = [0; ROW_DIGITS];
    let (o0, acc) = step(&acc, 0, x[0], y);
    let (o1, acc) = step(
        &acc,
        0,
        x[1],
        &[y[0], y[1], y[2], y[3], y[4], y[5], y[6], 0],
    );
    let (o2, acc) = step(&acc, 0, x[2], &[y[0], y[1], y[2], y[3], y[4], y[5], 0, 0]);
    let (o3, acc) = step(&acc, 0, x[3], &[y[0], y[1], y[2], y[3], y[4], 0, 0, 0]);
    let (o4, acc) = step(&acc, 0, x[4], &[y[0], y[1], y[2], y[3], 0, 0, 0, 0]);
    let (o5, acc) = step(&acc, 0, x[5], &[y[0], y[1], y[2], 0, 0, 0, 0, 0]);
    let (o6, acc) = step(&acc, 0, x[6], &[y[0], y[1], 0, 0, 0, 0, 0, 0]);
    let (o7, _) = step(&acc, 0, x[7], &[y[0], 0, 0, 0, 0, 0, 0, 0]);
    [o0, o1, o2, o3, o4, o5, o6, o7]
}

fn neg_inverse_digits(p: &[u64; ROW_DIGITS]) -> [u64; ROW_DIGITS] {
    let mut x = [0u64; ROW_DIGITS];
    x[0] = neg_inverse_word(p[0]).wrapping_neg();
    let mut two = [0u64; ROW_DIGITS];
    two[0] = 2;
    let mut round = 0;
    // Bound: `round` rises by one each pass and stops at `INVERSE_ROUNDS`.
    while round < INVERSE_ROUNDS {
        let (factor, _) = sub(&two, &low_product(p, &x));
        x = low_product(&x, &factor);
        round += 1;
    }
    sub(&[0; ROW_DIGITS], &x).0
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `finish_spec` proves every index in range"
)]
fn finish<const N: usize, const W: usize>(t: &[u64; W], top: u64, p: &[u64; N]) -> [u64; N] {
    assert!(W == 2 * N, "W is 2N");
    let keep = top == 0 && upper_less(t, p);
    let mut out = [0u64; N];
    let mut borrow = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        if keep {
            out[i] = t[N + i];
        } else {
            (out[i], borrow) = sbb(t[N + i], p[i], borrow);
        }
        i += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `upper_less_spec` proves every index in range"
)]
fn upper_less<const N: usize, const W: usize>(t: &[u64; W], p: &[u64; N]) -> bool {
    assert!(W == 2 * N, "W is 2N");
    let mut i = N;
    // Bound: `i` falls by one each pass and stops at 0.
    while i > 0 {
        i -= 1;
        if t[N + i] != p[i] {
            return t[N + i] < p[i];
        }
    }
    false
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `less_spec` proves every index in range"
)]
fn less<const N: usize>(a: &[u64; N], b: &[u64; N]) -> bool {
    let mut i = N;
    // Bound: `i` falls by one each pass and stops at 0.
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    false
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `to_montgomery_spec` proves every index in range"
)]
#[inline(never)]
fn to_montgomery<const N: usize>(x: &[u64; N], p: &[u64; N]) -> [u64; N] {
    let bits = bit_length(p);
    assert!(bits >= 2 && bits <= WORD_BITS * N, "p has 2 to 64N bits");
    let used = bits.div_ceil(WORD_BITS);
    #[expect(clippy::cast_possible_truncation, reason = "the shift is below a word")]
    let shift = (WORD_BITS * used - bits) as u32;
    let divisor = shifted_left(p, shift);
    let (negated, _) = sub(&[0; N], &divisor);
    let inverse = reciprocal(divisor[used - 1]);
    let mut even = shifted_left(x, shift);
    let mut odd = [0u64; N];
    let mut round = 0;
    // Bound: `round` rises by two each pass and stops at `N`, which is even.
    while round < N {
        times_word(
            &even,
            &mut odd,
            &divisor,
            &negated,
            estimate(&even, &divisor, used, inverse),
        );
        times_word(
            &odd,
            &mut even,
            &divisor,
            &negated,
            estimate(&odd, &divisor, used, inverse),
        );
        round += 2;
    }
    shifted_right(&even, shift)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `times_word_spec` proves every index in range"
)]
fn times_word<const N: usize>(
    remainder: &[u64; N],
    out: &mut [u64; N],
    divisor: &[u64; N],
    negated: &[u64; N],
    quotient: u64,
) {
    assert!(
        N.is_multiple_of(ROW_DIGITS),
        "the chains run eight limbs at a time"
    );
    let (mut high, mut carries) = (0, (0, 0));
    let mut i = 0;
    // Bound: `i` rises by `ROW_DIGITS` each pass and stops at `N`.
    while i < N {
        let previous = if i == 0 { 0 } else { remainder[i - 1] };
        let shifted = [
            previous,
            remainder[i],
            remainder[i + 1],
            remainder[i + 2],
            remainder[i + 3],
            remainder[i + 4],
            remainder[i + 5],
            remainder[i + 6],
        ];
        let (words, next, next_carries) =
            chain(&shifted, quotient, &digits(negated, i), high, carries);
        place(out, i, &words);
        (high, carries) = (next, next_carries);
        i += ROW_DIGITS;
    }
    let top = u128::from(remainder[N - 1])
        + u128::from(high)
        + u128::from(carries.0)
        + u128::from(carries.1);
    let mut done = false;
    if top >= u128::from(quotient) {
        let mut excess = top - u128::from(quotient);
        let mut fixes = 0;
        // Bound: `fixes` rises by one each pass and stops past `MAX_FIXES`.
        while !done && fixes <= MAX_FIXES {
            if excess == 0 && less(out, divisor) {
                done = true;
            } else {
                excess = excess.wrapping_sub(u128::from(subtract(out, divisor)));
                fixes += 1;
            }
        }
    }
    if !done {
        word_doubled(remainder, out, divisor);
    }
}

#[inline(never)]
fn word_doubled<const N: usize>(remainder: &[u64; N], out: &mut [u64; N], divisor: &[u64; N]) {
    *out = doubled(remainder, 0, WORD_BITS, divisor);
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `subtract_spec` proves every index in range"
)]
fn subtract<const N: usize>(out: &mut [u64; N], d: &[u64; N]) -> u64 {
    let mut borrow = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        (out[i], borrow) = sbb(out[i], d[i], borrow);
        i += 1;
    }
    borrow
}

#[expect(clippy::inline_always, reason = "the chain stays in its caller's loop")]
#[inline(always)]
fn chain(
    u: &[u64; ROW_DIGITS],
    q: u64,
    n: &[u64; ROW_DIGITS],
    high: u64,
    carries: (u64, u64),
) -> ([u64; ROW_DIGITS], u64, (u64, u64)) {
    let (l0, h0) = mac(0, q, n[0], 0);
    let (l1, h1) = mac(0, q, n[1], 0);
    let (l2, h2) = mac(0, q, n[2], 0);
    let (l3, h3) = mac(0, q, n[3], 0);
    let (l4, h4) = mac(0, q, n[4], 0);
    let (l5, h5) = mac(0, q, n[5], 0);
    let (l6, h6) = mac(0, q, n[6], 0);
    let (l7, h7) = mac(0, q, n[7], 0);
    let (s0, c) = adc(u[0], l0, carries.0);
    let (s1, c) = adc(u[1], l1, c);
    let (s2, c) = adc(u[2], l2, c);
    let (s3, c) = adc(u[3], l3, c);
    let (s4, c) = adc(u[4], l4, c);
    let (s5, c) = adc(u[5], l5, c);
    let (s6, c) = adc(u[6], l6, c);
    let (s7, low_carry) = adc(u[7], l7, c);
    let (o0, c) = adc(s0, high, carries.1);
    let (o1, c) = adc(s1, h0, c);
    let (o2, c) = adc(s2, h1, c);
    let (o3, c) = adc(s3, h2, c);
    let (o4, c) = adc(s4, h3, c);
    let (o5, c) = adc(s5, h4, c);
    let (o6, c) = adc(s6, h5, c);
    let (o7, high_carry) = adc(s7, h6, c);
    (
        [o0, o1, o2, o3, o4, o5, o6, o7],
        h7,
        (low_carry, high_carry),
    )
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `estimate_spec` proves every index in range"
)]
fn estimate<const N: usize>(r: &[u64; N], d: &[u64; N], used: usize, inverse: u64) -> u64 {
    assert!(used >= 1 && used <= N, "d uses 1 to N limbs");
    let top = r[used - 1];
    let next = if used >= 2 { r[used - 2] } else { 0 };
    let after = if used >= 3 { r[used - 3] } else { 0 };
    let divisor = d[used - 1];
    let second = if used >= 2 { d[used - 2] } else { 0 };
    if top >= divisor {
        return u64::MAX;
    }
    let (mut q, mut remainder) = divided(top, next, divisor, inverse);
    let mut round = 0;
    // Bound: `round` rises by one each pass and stops at `REFINEMENTS`.
    while round < REFINEMENTS && q > 0 {
        if u128::from(q) * u128::from(second) <= (u128::from(remainder) << 64 | u128::from(after)) {
            return q;
        }
        q -= 1;
        let (sum, overflow) = remainder.overflowing_add(divisor);
        if overflow {
            return q;
        }
        remainder = sum;
        round += 1;
    }
    q
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "the quotient estimate is any word: `times_word` checks it"
)]
fn divided(high: u64, low: u64, divisor: u64, reciprocal: u64) -> (u64, u64) {
    let numerator = (u128::from(high) << 64) | u128::from(low);
    let product = u128::from(reciprocal)
        .wrapping_mul(u128::from(high))
        .wrapping_add(numerator);
    let (fraction, mut q) = (product as u64, (product >> 64) as u64);
    q = q.wrapping_add(1);
    let mut remainder = low.wrapping_sub(q.wrapping_mul(divisor));
    if remainder > fraction {
        q = q.wrapping_sub(1);
        remainder = remainder.wrapping_add(divisor);
    }
    if remainder >= divisor {
        q = q.wrapping_add(1);
        remainder = remainder.wrapping_sub(divisor);
    }
    (q, remainder)
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "the reciprocal of a word with its top bit set is a word"
)]
fn reciprocal(divisor: u64) -> u64 {
    if divisor == 0 {
        return 0;
    }
    (u128::MAX / u128::from(divisor)).wrapping_sub(1 << 64) as u64
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `shifted_left_spec` proves every index in range"
)]
fn shifted_left<const N: usize>(v: &[u64; N], shift: u32) -> [u64; N] {
    assert!(shift < 64, "the shift is below a word");
    if shift == 0 {
        return *v;
    }
    let mut out = [0u64; N];
    let mut carry = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        out[i] = (v[i] << shift) | carry;
        carry = v[i] >> (64 - shift);
        i += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `shifted_right_spec` proves every index in range"
)]
fn shifted_right<const N: usize>(v: &[u64; N], shift: u32) -> [u64; N] {
    assert!(shift < 64, "the shift is below a word");
    if shift == 0 {
        return *v;
    }
    let mut out = [0u64; N];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        let high = if i + 1 < N {
            v[i + 1] << (64 - shift)
        } else {
            0
        };
        out[i] = (v[i] >> shift) | high;
        i += 1;
    }
    out
}
