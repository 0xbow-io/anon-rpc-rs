use ecc_field::Choice;

use crate::base_table::{BASE_ROWS, BASE_TABLE, ROW_ENTRIES, ROW_SPACING};
use crate::field::{FieldElement, LIMBS, Scalar};
use crate::point::ProjectivePoint;

const WINDOW_BITS: usize = 4;
const WINDOWS_PER_LIMB: usize = 64 / WINDOW_BITS;
const WINDOWS: usize = LIMBS * WINDOWS_PER_LIMB;
const VARIABLE_BITS: usize = 5;
const VARIABLE_ENTRIES: usize = 1 << (VARIABLE_BITS - 1);
const VARIABLE_WINDOWS: usize = (64 * LIMBS).div_ceil(VARIABLE_BITS);
const SIGNED_DIGITS: usize = WINDOWS + 1;

const _: () = assert!(
    BASE_ROWS * ROW_SPACING >= SIGNED_DIGITS && (BASE_ROWS - 1) * ROW_SPACING < SIGNED_DIGITS,
    "the comb's rows cover every digit, and its last row holds at least one"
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
fn multiples(base: &ProjectivePoint) -> [ProjectivePoint; VARIABLE_ENTRIES] {
    let mut table = [*base; VARIABLE_ENTRIES];
    let mut multiple = 2;
    // Bound: `multiple` rises by one each pass and stops at `VARIABLE_ENTRIES`.
    while multiple <= VARIABLE_ENTRIES {
        table[multiple - 1] = if multiple % 2 == 0 {
            table[multiple / 2 - 1].double()
        } else {
            table[multiple - 2].add(base)
        };
        multiple += 1;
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

fn double_variable_window(acc: &ProjectivePoint) -> ProjectivePoint {
    let mut out = *acc;
    let mut doubling = 0;
    // Bound: `doubling` rises by one each pass and stops at `VARIABLE_BITS`.
    while doubling < VARIABLE_BITS {
        out = out.double();
        doubling += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `variable_window_of_spec` proves every index in range"
)]
const fn variable_window_of(value: &[u64; LIMBS], window: usize) -> u64 {
    let bit = VARIABLE_BITS * window;
    let (limb, shift) = (bit / 64, bit % 64);
    let mut bits = value[limb] >> shift;
    if shift > 64 - VARIABLE_BITS && limb + 1 < LIMBS {
        bits |= value[limb + 1] << (64 - shift);
    }
    bits & (VARIABLE_ENTRIES as u64 * 2 - 1)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `variable_digits_spec` proves every index in range"
)]
fn variable_digits(k: &Scalar) -> [SignedDigit; VARIABLE_WINDOWS] {
    let value = k.to_canonical();
    let mut digits = [ZERO_DIGIT; VARIABLE_WINDOWS];
    let mut carry = 0u64;
    let mut window = 0;
    // Bound: `window` rises by one each pass and stops at `VARIABLE_WINDOWS`.
    while window + 1 < VARIABLE_WINDOWS {
        let unsigned = variable_window_of(&value, window) + carry;
        carry = (unsigned + 16) >> VARIABLE_BITS;
        let negative = Choice::from_eq(carry, 1);
        let magnitude =
            (negative.mask() & (32 - unsigned)) | (negative.complement().mask() & unsigned);
        digits[window] = SignedDigit {
            magnitude,
            negative,
        };
        window += 1;
    }
    digits[VARIABLE_WINDOWS - 1] = SignedDigit {
        magnitude: variable_window_of(&value, VARIABLE_WINDOWS - 1) + carry,
        negative: Choice::FALSE,
    };
    digits
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `mul_variable_spec` proves every index in range"
)]
pub(crate) fn mul_variable(base: &ProjectivePoint, k: &Scalar) -> ProjectivePoint {
    let table = multiples(base);
    let digits = variable_digits(k);
    let mut acc = lookup(&table, digits[VARIABLE_WINDOWS - 1]);
    let mut window = VARIABLE_WINDOWS - 1;
    // Bound: `window` falls by one each pass and stops at 0.
    while window > 0 {
        window -= 1;
        acc = double_variable_window(&acc);
        acc = acc.add(&lookup(&table, digits[window]));
    }
    acc
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `lookup_spec` proves every index in range"
)]
fn lookup(table: &[ProjectivePoint; VARIABLE_ENTRIES], digit: SignedDigit) -> ProjectivePoint {
    let mut out = ProjectivePoint::IDENTITY;
    let mut index = 0;
    // Bound: `index` rises by one each pass and stops at `VARIABLE_ENTRIES`.
    while index < VARIABLE_ENTRIES {
        let hit = Choice::from_eq(index as u64 + 1, digit.magnitude);
        out = ProjectivePoint::select(&out, &table[index], hit);
        index += 1;
    }
    out.negate_if(digit.negative)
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
    offset: usize,
) -> ProjectivePoint {
    let mut out = *acc;
    let mut row = 0;
    // Bound: `row` rises by one each pass and stops at `BASE_ROWS`.
    while row < BASE_ROWS && ROW_SPACING * row + offset < SIGNED_DIGITS {
        out = add_row_entry(&out, &BASE_TABLE[row], digits[ROW_SPACING * row + offset]);
        row += 1;
    }
    out
}

pub(crate) fn mul_base(k: &Scalar) -> ProjectivePoint {
    let digits = signed_digits(k);
    let mut offset = ROW_SPACING - 1;
    let mut acc = add_rows(&ProjectivePoint::IDENTITY, &digits, offset);
    // Bound: `offset` falls by one each pass and stops at 0.
    while offset > 0 {
        offset -= 1;
        acc = add_rows(&double_window(&acc), &digits, offset);
    }
    acc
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
