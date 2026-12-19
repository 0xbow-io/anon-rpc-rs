use ecc_field::Choice;

use crate::base_table::{BASE_ROWS, BASE_TABLE, ROW_ENTRIES};
use crate::field::{FieldElement, LIMBS, Scalar};
use crate::point::ProjectivePoint;

const WINDOW_BITS: usize = 4;
const WINDOW_ENTRIES: usize = 1 << WINDOW_BITS;
const WINDOWS_PER_LIMB: usize = 64 / WINDOW_BITS;
const WINDOWS: usize = LIMBS * WINDOWS_PER_LIMB;
const SIGNED_DIGITS: usize = WINDOWS + 1;

const _: () = assert!(
    2 * BASE_ROWS == SIGNED_DIGITS + 1,
    "the comb's rows cover the even digits, and all but the last row the odd ones"
);

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `window_of_spec` proves every index in range"
)]
const fn window_of(value: &[u64; LIMBS], window: usize) -> u64 {
    (value[window / WINDOWS_PER_LIMB] >> (WINDOW_BITS * (window % WINDOWS_PER_LIMB))) & 0xf
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `multiples_spec` proves every index in range"
)]
fn multiples(base: &ProjectivePoint) -> [ProjectivePoint; WINDOW_ENTRIES] {
    let mut table = [ProjectivePoint::IDENTITY; WINDOW_ENTRIES];
    let mut entry = 1;
    // Bound: `entry` rises by one each pass and stops at `WINDOW_ENTRIES`.
    while entry < WINDOW_ENTRIES {
        table[entry] = table[entry - 1].add(base);
        entry += 1;
    }
    table
}

fn double_window(acc: &ProjectivePoint) -> ProjectivePoint {
    let mut out = *acc;
    let mut doubling = 0;
    // Bound: `doubling` rises by one each pass and stops at `WINDOW_BITS`.
    while doubling < WINDOW_BITS {
        out = out.double();
        doubling += 1;
    }
    out
}

pub(crate) fn mul_variable(base: &ProjectivePoint, k: &Scalar) -> ProjectivePoint {
    let table = multiples(base);
    let value = k.to_canonical();
    let mut acc = ProjectivePoint::IDENTITY;
    let mut window = WINDOWS;
    // Bound: `window` falls by one each pass and stops at 0.
    while window > 0 {
        window -= 1;
        acc = double_window(&acc);
        acc = acc.add(&lookup(&table, window_of(&value, window)));
    }
    acc
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `lookup_spec` proves every index in range"
)]
fn lookup(table: &[ProjectivePoint; WINDOW_ENTRIES], digit: u64) -> ProjectivePoint {
    let mut out = ProjectivePoint::IDENTITY;
    let mut index = 0;
    // Bound: `index` rises by one each pass and stops at `WINDOW_ENTRIES`.
    while index < WINDOW_ENTRIES {
        let hit = Choice::from_eq(index as u64, digit);
        out = ProjectivePoint::select(&out, &table[index], hit);
        index += 1;
    }
    out
}

#[derive(Clone, Copy)]
struct SignedDigit {
    magnitude: u64,
    negative: Choice,
}

const ZERO_DIGIT: SignedDigit = SignedDigit {
    magnitude: 0,
    negative: Choice::FALSE,
};

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `signed_digits_spec` proves every index in range"
)]
fn signed_digits(k: &Scalar) -> [SignedDigit; SIGNED_DIGITS] {
    let value = k.to_canonical();
    let mut digits = [ZERO_DIGIT; SIGNED_DIGITS];
    let mut carry = 0u64;
    let mut window = 0;
    // Bound: `window` rises by one each pass and stops at `WINDOWS`.
    while window < WINDOWS {
        let unsigned = window_of(&value, window) + carry;
        carry = (unsigned + 8) >> WINDOW_BITS;
        let negative = Choice::from_eq(carry, 1);
        let magnitude =
            (negative.mask() & (16 - unsigned)) | (negative.complement().mask() & unsigned);
        digits[window] = SignedDigit {
            magnitude,
            negative,
        };
        window += 1;
    }
    digits[WINDOWS] = SignedDigit {
        magnitude: carry,
        negative: Choice::FALSE,
    };
    digits
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `add_rows_spec` proves every index in range"
)]
fn add_rows(
    acc: &ProjectivePoint,
    digits: &[SignedDigit; SIGNED_DIGITS],
    parity: usize,
) -> ProjectivePoint {
    let mut out = *acc;
    let mut row = 0;
    // Bound: `row` rises by one each pass and stops at `BASE_ROWS`.
    while row < BASE_ROWS && 2 * row + parity < SIGNED_DIGITS {
        out = add_row_entry(&out, &BASE_TABLE[row], digits[2 * row + parity]);
        row += 1;
    }
    out
}

pub(crate) fn mul_base(k: &Scalar) -> ProjectivePoint {
    let digits = signed_digits(k);
    let odd = add_rows(&ProjectivePoint::IDENTITY, &digits, 1);
    add_rows(&double_window(&odd), &digits, 0)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `row_lookup_spec` proves every index in range"
)]
fn row_lookup(
    row: &[[FieldElement; 2]; ROW_ENTRIES],
    magnitude: u64,
) -> (FieldElement, FieldElement) {
    let mut x = row[0][0];
    let mut y = row[0][1];
    let mut entry = 1;
    // Bound: `entry` rises by one each pass and stops at `ROW_ENTRIES`.
    while entry < ROW_ENTRIES {
        let hit = Choice::from_eq(entry as u64 + 1, magnitude);
        x = FieldElement::select(&x, &row[entry][0], hit);
        y = FieldElement::select(&y, &row[entry][1], hit);
        entry += 1;
    }
    (x, y)
}

fn add_row_entry(
    acc: &ProjectivePoint,
    row: &[[FieldElement; 2]; ROW_ENTRIES],
    digit: SignedDigit,
) -> ProjectivePoint {
    let (x, y) = row_lookup(row, digit.magnitude);
    let y = FieldElement::select(&y, &y.neg(), digit.negative);
    let sum = acc.add_affine(&x, &y);
    ProjectivePoint::select(&sum, acc, Choice::from_eq(digit.magnitude, 0))
}
