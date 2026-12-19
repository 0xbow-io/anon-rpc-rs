use ecc_field::Choice;

use crate::base_table::{BASE_ROWS, BASE_TABLE, ENTRY_WORDS, ROW_ENTRIES};
use crate::field::{FieldElement, LIMBS, Scalar, is_high};
use crate::point::ProjectivePoint;

const WINDOW_BITS: usize = 4;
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

const LAMBDA: Scalar = Scalar::from_canonical_const(&[
    0xdf02_967c_1b23_bd72,
    0x122e_22ea_2081_6678,
    0xa526_1c02_8812_645a,
    0x5363_ad4c_c05c_30e0,
]);

const BETA: FieldElement = FieldElement::from_canonical_const(&[
    0xc139_6c28_7195_01ee,
    0x9cf0_4975_12f5_8995,
    0x6e64_479e_ac34_34e9,
    0x7ae9_6a2b_657c_0710,
]);

const MINUS_B1: Scalar = Scalar::from_canonical_const(&[
    0x6f54_7fa9_0abf_e4c3,
    0xe443_7ed6_010e_8828,
    0x0000_0000_0000_0000,
    0x0000_0000_0000_0000,
]);
const MINUS_B2: Scalar = Scalar::from_canonical_const(&[
    0xd765_cda8_3db1_562c,
    0x8a28_0ac5_0774_346d,
    0xffff_ffff_ffff_fffe,
    0xffff_ffff_ffff_ffff,
]);

const G1: [u64; LIMBS] = [
    0xe893_209a_45db_b031,
    0x3daa_8a14_71e8_ca7f,
    0xe86c_90e4_9284_eb15,
    0x3086_d221_a7d4_6bcd,
];
const G2: [u64; LIMBS] = [
    0x1571_b4ae_8ac4_7f71,
    0x2212_08ac_9df5_06c6,
    0x6f54_7fa9_0abf_e4c4,
    0xe443_7ed6_010e_8828,
];

const fn cube_roots_of_unity() -> bool {
    let lambda = LAMBDA.mul(&LAMBDA).mul(&LAMBDA).to_canonical();
    let beta = BETA.mul(&BETA).mul(&BETA).eq_vartime(&FieldElement::ONE);
    lambda[0] == 1 && lambda[1] == 0 && lambda[2] == 0 && lambda[3] == 0 && beta
}

const _: () = assert!(cube_roots_of_unity(), "λ and β are cube roots of unity");

#[expect(
    clippy::cast_possible_truncation,
    reason = "the low and high words of a 128-bit sum"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `mul_shift_384_spec` proves every index in range"
)]
const fn mul_shift_384(k: &[u64; LIMBS], g: &[u64; LIMBS]) -> [u64; LIMBS] {
    let mut wide = [0u64; 2 * LIMBS];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        let mut carry = 0u64;
        let mut j = 0;
        // Bound: `j` rises by one each pass and stops at `LIMBS`.
        while j < LIMBS {
            let sum = wide[i + j] as u128 + k[i] as u128 * g[j] as u128 + carry as u128;
            wide[i + j] = sum as u64;
            carry = (sum >> 64) as u64;
            j += 1;
        }
        wide[i + LIMBS] = carry;
        i += 1;
    }
    let round = wide[5] >> 63;
    let (low, carry) = wide[6].overflowing_add(round);
    [low, wide[7] + carry as u64, 0, 0]
}

fn split(k: &Scalar) -> (Scalar, Scalar) {
    let value = k.to_canonical();
    let (c1, below1) = Scalar::from_canonical(&mul_shift_384(&value, &G1));
    let (c2, below2) = Scalar::from_canonical(&mul_shift_384(&value, &G2));
    assert!(
        below1.to_bool() && below2.to_bool(),
        "rounded quotients are below 2^128"
    );
    let r2 = c1.mul(&MINUS_B1).add(&c2.mul(&MINUS_B2));
    let r1 = k.sub(&r2.mul(&LAMBDA));
    (r1, r2)
}

fn magnitude(r: &Scalar) -> ([u64; LIMBS], Choice) {
    let negative = is_high(&r.to_canonical());
    let value = Scalar::select(r, &r.neg(), negative).to_canonical();
    assert!(
        value[2] == 0 && value[3] == 0,
        "a split scalar is below 2^128 in magnitude"
    );
    (value, negative)
}

const GLV_WINDOW_BITS: usize = 5;
const GLV_DIGITS: usize = 26;
const GLV_ENTRIES: usize = 1 << (GLV_WINDOW_BITS - 1);

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `glv_window_of_spec` proves every index in range"
)]
const fn glv_window_of(value: &[u64; LIMBS], bit: usize) -> u64 {
    let limb = bit / 64;
    let shift = bit % 64;
    let low = value[limb] >> shift;
    let high = if shift + GLV_WINDOW_BITS > 64 {
        value[limb + 1] << (64 - shift)
    } else {
        0
    };
    (low | high) & ((1 << GLV_WINDOW_BITS) - 1)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `glv_digits_spec` proves every index in range"
)]
fn glv_digits(value: &[u64; LIMBS]) -> [SignedDigit; GLV_DIGITS] {
    let mut digits = [ZERO_DIGIT; GLV_DIGITS];
    let mut carry = 0u64;
    let mut window = 0;
    // Bound: `window` rises by one each pass and stops at `GLV_DIGITS`.
    while window < GLV_DIGITS {
        let unsigned = glv_window_of(value, GLV_WINDOW_BITS * window) + carry;
        carry = (unsigned + 16) >> GLV_WINDOW_BITS;
        let negative = Choice::from_eq(carry, 1);
        let magnitude =
            (negative.mask() & (32 - unsigned)) | (negative.complement().mask() & unsigned);
        digits[window] = SignedDigit {
            magnitude,
            negative,
        };
        window += 1;
    }
    digits
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `glv_multiples_spec` proves every index in range"
)]
fn glv_multiples(base: &ProjectivePoint) -> [ProjectivePoint; GLV_ENTRIES] {
    let mut table = [*base; GLV_ENTRIES];
    let mut entry = 1;
    // Bound: `entry` rises by one each pass and stops at `GLV_ENTRIES`.
    while entry < GLV_ENTRIES {
        table[entry] = table[entry - 1].add(base);
        entry += 1;
    }
    table
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `endomorphism_spec` proves every index in range"
)]
fn endomorphism(table: &[ProjectivePoint; GLV_ENTRIES]) -> [ProjectivePoint; GLV_ENTRIES] {
    let mut out = *table;
    let mut entry = 0;
    // Bound: `entry` rises by one each pass and stops at `GLV_ENTRIES`.
    while entry < GLV_ENTRIES {
        out[entry].x = BETA.mul(&table[entry].x);
        entry += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `glv_lookup_spec` proves every index in range"
)]
fn glv_lookup(
    table: &[ProjectivePoint; GLV_ENTRIES],
    digit: SignedDigit,
    flip: Choice,
) -> ProjectivePoint {
    let mut out = ProjectivePoint::IDENTITY;
    let mut entry = 0;
    // Bound: `entry` rises by one each pass and stops at `GLV_ENTRIES`.
    while entry < GLV_ENTRIES {
        let hit = Choice::from_eq(entry as u64 + 1, digit.magnitude);
        out = ProjectivePoint::select(&out, &table[entry], hit);
        entry += 1;
    }
    let negate = Choice::from_bit((digit.negative.mask() ^ flip.mask()) & 1);
    ProjectivePoint::select(&out, &out.neg(), negate)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `add_glv_window_spec` proves every index in range"
)]
fn add_glv_window(
    acc: &ProjectivePoint,
    tables: &[[ProjectivePoint; GLV_ENTRIES]; 2],
    digits: &[[SignedDigit; GLV_DIGITS]; 2],
    signs: &[Choice; 2],
    window: usize,
) -> ProjectivePoint {
    let acc = acc.add(&glv_lookup(&tables[0], digits[0][window], signs[0]));
    acc.add(&glv_lookup(&tables[1], digits[1][window], signs[1]))
}

fn double_glv_window(acc: &ProjectivePoint) -> ProjectivePoint {
    let mut out = *acc;
    let mut doubling = 0;
    // Bound: `doubling` rises by one each pass and stops at `GLV_WINDOW_BITS`.
    while doubling < GLV_WINDOW_BITS {
        out = out.double();
        doubling += 1;
    }
    out
}

pub(crate) fn mul_variable(base: &ProjectivePoint, k: &Scalar) -> ProjectivePoint {
    let (r1, r2) = split(k);
    let (m1, negative1) = magnitude(&r1);
    let (m2, negative2) = magnitude(&r2);
    let table = glv_multiples(base);
    let tables = [table, endomorphism(&table)];
    let digits = [glv_digits(&m1), glv_digits(&m2)];
    let signs = [negative1, negative2];
    let mut acc = add_glv_window(
        &ProjectivePoint::IDENTITY,
        &tables,
        &digits,
        &signs,
        GLV_DIGITS - 1,
    );
    let mut window = GLV_DIGITS - 1;
    // Bound: `window` falls by one each pass and stops at 0.
    while window > 0 {
        window -= 1;
        acc = add_glv_window(&double_glv_window(&acc), &tables, &digits, &signs, window);
    }
    acc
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
    row: &[[u64; ENTRY_WORDS]; ROW_ENTRIES],
    magnitude: u64,
) -> (FieldElement, FieldElement) {
    let zero = Choice::from_eq(magnitude, 0).mask();
    let mut words = [0u64; ENTRY_WORDS];
    let mut word = 0;
    // Bound: `word` rises by one each pass and stops at `ENTRY_WORDS`.
    while word < ENTRY_WORDS {
        words[word] = zero & row[0][word];
        word += 1;
    }
    let mut entry = 0;
    // Bound: `entry` rises by one each pass and stops at `ROW_ENTRIES`.
    while entry < ROW_ENTRIES {
        let hit = Choice::from_eq(entry as u64 + 1, magnitude).mask();
        let mut word = 0;
        // Bound: `word` rises by one each pass and stops at `ENTRY_WORDS`.
        while word < ENTRY_WORDS {
            words[word] |= hit & row[entry][word];
            word += 1;
        }
        entry += 1;
    }
    let [x0, x1, x2, x3, y0, y1, y2, y3] = words;
    (
        FieldElement::from_u64_limbs(&[x0, x1, x2, x3]),
        FieldElement::from_u64_limbs(&[y0, y1, y2, y3]),
    )
}

fn add_row_entry(
    acc: &ProjectivePoint,
    row: &[[u64; ENTRY_WORDS]; ROW_ENTRIES],
    digit: SignedDigit,
) -> ProjectivePoint {
    let (x, y) = row_lookup(row, digit.magnitude);
    let y = FieldElement::select(&y, &y.neg(), digit.negative);
    let sum = acc.add_affine(&x, &y);
    ProjectivePoint::select(&sum, acc, Choice::from_eq(digit.magnitude, 0))
}

const BASE_NAF_WIDTH: u32 = 7;
const POINT_NAF_WIDTH: u32 = 5;
const BASE_ODD_ENTRIES: usize = 1 << (BASE_NAF_WIDTH - 2);
const POINT_ODD_ENTRIES: usize = 1 << (POINT_NAF_WIDTH - 2);
const NAF_DIGITS: usize = 129;

static BASE_ODD_MULTIPLES: [[FieldElement; 2]; BASE_ODD_ENTRIES] = base_odd_multiples();

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `base_odd_spec` proves every index in range"
)]
const fn base_odd_multiples() -> [[FieldElement; 2]; BASE_ODD_ENTRIES] {
    let g = ProjectivePoint::GENERATOR;
    let g2 = g.double();
    let mut multiple = g;
    let mut table = [[FieldElement::ZERO; 2]; BASE_ODD_ENTRIES];
    let mut entry = 0;
    // Bound: `entry` rises by one each pass and stops at `BASE_ODD_ENTRIES`.
    while entry < BASE_ODD_ENTRIES {
        let (x, y) = multiple.to_affine_vartime();
        table[entry] = [x, y];
        multiple = multiple.add(&g2);
        entry += 1;
    }
    table
}

#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    reason = "a window below 2^width, and a digit below 2^(width − 1) in magnitude"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `naf_spec` proves every index in range"
)]
const fn non_adjacent_form(value: &[u64; LIMBS], width: u32) -> [i8; NAF_DIGITS] {
    let window_mask = (1u64 << width) - 1;
    let half = 1u64 << (width - 1);
    let mut naf = [0i8; NAF_DIGITS];
    let mut carry = 0u64;
    let mut position = 0;
    // Bound: `position` rises by one each pass and stops at `NAF_DIGITS`.
    while position < NAF_DIGITS {
        let limb = position / 64;
        let bit = position % 64;
        let bits = if bit + width as usize <= 64 {
            value[limb] >> bit
        } else {
            (value[limb] >> bit) | (value[limb + 1] << (64 - bit))
        };
        let window = carry + (bits & window_mask);
        if window & 1 == 0 {
            position += 1;
            continue;
        }
        let digit = if window < half {
            carry = 0;
            window as i64
        } else {
            carry = 1;
            window as i64 - (1i64 << width)
        };
        naf[position] = digit as i8;
        position += width as usize;
    }
    naf
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `point_odd_spec` proves every index in range"
)]
fn point_odd_multiples(base: &ProjectivePoint) -> [ProjectivePoint; POINT_ODD_ENTRIES] {
    let double = base.double();
    let mut table = [*base; POINT_ODD_ENTRIES];
    let mut entry = 1;
    // Bound: `entry` rises by one each pass and stops at `POINT_ODD_ENTRIES`.
    while entry < POINT_ODD_ENTRIES {
        table[entry] = table[entry - 1].add(&double);
        entry += 1;
    }
    table
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `add_base_digit_spec` proves every index in range"
)]
fn add_base_digit(acc: &ProjectivePoint, digit: i8, lambda: bool, negate: bool) -> ProjectivePoint {
    let [x, y] = BASE_ODD_MULTIPLES[usize::from(digit.unsigned_abs() / 2)];
    let x = if lambda { BETA.mul(&x) } else { x };
    let y = if (digit < 0) == negate { y } else { y.neg() };
    acc.add_affine(&x, &y)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `add_point_digit_spec` proves every index in range"
)]
fn add_point_digit(
    acc: &ProjectivePoint,
    table: &[ProjectivePoint; POINT_ODD_ENTRIES],
    digit: i8,
    negate: bool,
) -> ProjectivePoint {
    let entry = table[usize::from(digit.unsigned_abs() / 2)];
    acc.add(&if (digit < 0) == negate {
        entry
    } else {
        entry.neg()
    })
}

fn split_magnitudes(k: &Scalar) -> ([[u64; LIMBS]; 2], [bool; 2]) {
    let (r1, r2) = split(k);
    let (m1, negative1) = magnitude(&r1);
    let (m2, negative2) = magnitude(&r2);
    ([m1, m2], [negative1.to_bool(), negative2.to_bool()])
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `double_mul_vartime_spec` proves every index in range"
)]
pub(crate) fn double_mul_vartime(u1: &Scalar, u2: &Scalar, q: &ProjectivePoint) -> ProjectivePoint {
    let (base_halves, base_negative) = split_magnitudes(u1);
    let (point_halves, point_negative) = split_magnitudes(u2);
    let base_nafs = [
        non_adjacent_form(&base_halves[0], BASE_NAF_WIDTH),
        non_adjacent_form(&base_halves[1], BASE_NAF_WIDTH),
    ];
    let point_nafs = [
        non_adjacent_form(&point_halves[0], POINT_NAF_WIDTH),
        non_adjacent_form(&point_halves[1], POINT_NAF_WIDTH),
    ];
    let table = point_odd_multiples(q);
    let tables = [table, endomorphism_odd(&table)];
    let mut acc = ProjectivePoint::IDENTITY;
    let mut started = false;
    let mut position = NAF_DIGITS;
    // Bound: `position` falls by one each pass and stops at 0.
    while position > 0 {
        position -= 1;
        if started {
            acc = acc.double();
        }
        let mut half = 0;
        // Bound: `half` rises by one each pass and stops at `2`.
        while half < 2 {
            let digit = base_nafs[half][position];
            if digit != 0 {
                acc = add_base_digit(&acc, digit, half == 1, base_negative[half]);
                started = true;
            }
            let digit = point_nafs[half][position];
            if digit != 0 {
                acc = add_point_digit(&acc, &tables[half], digit, point_negative[half]);
                started = true;
            }
            half += 1;
        }
    }
    acc
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `endomorphism_odd_spec` proves every index in range"
)]
fn endomorphism_odd(
    table: &[ProjectivePoint; POINT_ODD_ENTRIES],
) -> [ProjectivePoint; POINT_ODD_ENTRIES] {
    let mut out = *table;
    let mut entry = 0;
    // Bound: `entry` rises by one each pass and stops at `POINT_ODD_ENTRIES`.
    while entry < POINT_ODD_ENTRIES {
        out[entry].x = BETA.mul(&table[entry].x);
        entry += 1;
    }
    out
}
