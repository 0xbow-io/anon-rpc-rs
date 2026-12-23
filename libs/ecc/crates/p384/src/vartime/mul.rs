use super::point::{Affine, Jacobian};
use super::table::{G_ODD, G_WIDTH, TABLE_ENTRIES};
use crate::field::{FieldElement, LIMBS, order};
use crate::sec1::AffinePoint;

type Limbs = [u64; LIMBS];

const SCALAR_BITS: usize = 64 * LIMBS;

const DIGITS: usize = SCALAR_BITS + 1;

const Q_WIDTH: u32 = 5;

const Q_ENTRIES: usize = 1 << (Q_WIDTH - 2);

const MAX_WIDTH: u32 = 8;

const _: () = assert!(
    G_WIDTH <= MAX_WIDTH && Q_WIDTH <= MAX_WIDTH,
    "a digit fits an i8"
);
const _: () = assert!(
    Q_WIDTH >= 2 && G_WIDTH >= 2,
    "a NAF digit is odd and nonzero"
);

#[expect(
    clippy::indexing_slicing,
    reason = "`at` is below `DIGITS`, so `at / 64` is at most `LIMBS`, which the guard skips"
)]
const fn bits_at(value: &Limbs, at: usize, width: u32) -> u64 {
    let limb = at / 64;
    let shift = at % 64;
    if limb >= LIMBS {
        return 0;
    }
    let mut window = value[limb] >> shift;
    if shift != 0 && limb + 1 < LIMBS {
        window |= value[limb + 1] << (64 - shift);
    }
    window & ((1u64 << width) - 1)
}

#[expect(
    clippy::indexing_slicing,
    reason = "`at` is below `DIGITS` inside the loop"
)]
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    reason = "a window is below 2^MAX_WIDTH, so the digit fits an i8"
)]
fn naf(value: &Limbs, width: u32) -> [i8; DIGITS] {
    assert!(width >= 2, "a NAF digit is odd and nonzero");
    assert!(width <= MAX_WIDTH, "a digit fits an i8");
    let full = 1u64 << width;
    let half = full >> 1;
    let mut digits = [0i8; DIGITS];
    let mut carry = 0u64;
    let mut at = 0;
    // Bound: `at` rises by one or by `width` each pass and stops at `DIGITS`.
    while at < DIGITS {
        if bits_at(value, at, 1) == carry {
            at += 1;
            continue;
        }
        let window = carry + bits_at(value, at, width);
        if window < half {
            digits[at] = window as i8;
            carry = 0;
        } else {
            digits[at] = (window as i64 - full as i64) as i8;
            carry = 1;
        }
        at += width as usize;
    }
    assert!(
        carry == 0,
        "the NAF of a value below 2^384 ends inside its digits"
    );
    digits
}

#[expect(
    clippy::indexing_slicing,
    reason = "`entry` stops at `Q_ENTRIES`, the table's length"
)]
fn q_odd(q: &Affine) -> [Jacobian; Q_ENTRIES] {
    let twice = q.jacobian().double();
    let mut out = [q.jacobian(); Q_ENTRIES];
    let mut entry = 1;
    // Bound: `entry` rises by one each pass and stops at `Q_ENTRIES`.
    while entry < Q_ENTRIES {
        out[entry] = out[entry - 1].add(&twice);
        entry += 1;
    }
    out
}

#[expect(
    clippy::cast_sign_loss,
    reason = "callers pass a digit's magnitude, which is positive"
)]
const fn index_of(magnitude: i8) -> usize {
    (magnitude as usize) >> 1
}

#[expect(
    clippy::indexing_slicing,
    reason = "a width-Q_WIDTH digit indexes below Q_ENTRIES (`naf` bounds its magnitude)"
)]
fn add_q(acc: &Jacobian, table: &[Jacobian; Q_ENTRIES], digit: i8) -> Jacobian {
    if digit > 0 {
        acc.add(&table[index_of(digit)])
    } else {
        acc.add(&table[index_of(-digit)].neg())
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "a width-G_WIDTH digit indexes below TABLE_ENTRIES (`naf` bounds its magnitude)"
)]
fn add_g(acc: &Jacobian, digit: i8) -> Jacobian {
    if digit > 0 {
        acc.add_affine(&G_ODD[index_of(digit)])
    } else {
        acc.add_affine(&G_ODD[index_of(-digit)].neg())
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`at` is below `DIGITS` inside the loop"
)]
pub(crate) fn double_mul(u1: &Limbs, u2: &Limbs, q: &AffinePoint) -> Jacobian {
    const _: () = assert!(
        TABLE_ENTRIES == 1 << (G_WIDTH - 2),
        "the table matches the width"
    );
    let q = Affine { x: q.x, y: q.y };
    let (g_digits, q_digits) = (naf(u1, G_WIDTH), naf(u2, Q_WIDTH));
    let table = q_odd(&q);
    let mut acc = Jacobian::IDENTITY;
    let mut at = DIGITS;
    // Bound: `at` falls by one each pass and stops at 0.
    while at > 0 {
        at -= 1;
        if !acc.is_identity() {
            acc = acc.double();
        }
        if q_digits[at] != 0 {
            acc = add_q(&acc, &table, q_digits[at]);
        }
        if g_digits[at] != 0 {
            acc = add_g(&acc, g_digits[at]);
        }
    }
    acc
}

fn x_is_value(point: &Jacobian, value: &Limbs) -> bool {
    let (element, below) = FieldElement::from_canonical(value);
    below.to_bool() && point.x_is(&element)
}

#[must_use]
#[expect(
    clippy::indexing_slicing,
    reason = "`i` is below `LIMBS` inside the loop"
)]
pub(crate) fn x_matches(point: &Jacobian, r: &Limbs) -> bool {
    if x_is_value(point, r) {
        return true;
    }
    let n = order();
    let mut sum = [0u64; LIMBS];
    let mut carry = false;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        let (s, c1) = r[i].overflowing_add(n[i]);
        let (s, c2) = s.overflowing_add(u64::from(carry));
        sum[i] = s;
        carry = c1 | c2;
        i += 1;
    }
    !carry && x_is_value(point, &sum)
}
