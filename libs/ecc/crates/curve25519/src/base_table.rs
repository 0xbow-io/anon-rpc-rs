mod data;

use crate::edwards::{D, D2};
use crate::field::{FIELD_BYTES, FieldElement, WORDS};

pub(crate) const DIGIT_BITS: usize = 5;
pub(crate) const BASE_ROWS: usize = 256 / DIGIT_BITS + 1;
pub(crate) const ROW_ENTRIES: usize = 1 << (DIGIT_BITS - 1);
pub(crate) const ODD_ENTRIES: usize = 64;
pub(crate) const NIELS_WORDS: usize = 3 * WORDS;

#[derive(Clone, Copy)]
pub(crate) struct AffineNiels {
    pub(crate) y_plus_x: FieldElement,
    pub(crate) y_minus_x: FieldElement,
    pub(crate) xy2d: FieldElement,
}

impl AffineNiels {
    pub(crate) const IDENTITY: Self = Self {
        y_plus_x: FieldElement::ONE,
        y_minus_x: FieldElement::ONE,
        xy2d: FieldElement::ZERO,
    };

    #[inline]
    pub(crate) const fn select(a: &Self, b: &Self, choice: ecc_field::Choice) -> Self {
        Self {
            y_plus_x: FieldElement::select(&a.y_plus_x, &b.y_plus_x, choice),
            y_minus_x: FieldElement::select(&a.y_minus_x, &b.y_minus_x, choice),
            xy2d: FieldElement::select(&a.xy2d, &b.xy2d, choice),
        }
    }

    #[inline]
    pub(crate) const fn neg(&self) -> Self {
        Self {
            y_plus_x: self.y_minus_x,
            y_minus_x: self.y_plus_x,
            xy2d: self.xy2d.neg(),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `niels_words_spec` proves every index in range"
    )]
    pub(crate) const fn words(&self) -> [u64; NIELS_WORDS] {
        let coordinates = [
            self.y_plus_x.words(),
            self.y_minus_x.words(),
            self.xy2d.words(),
        ];
        let mut words = [0u64; NIELS_WORDS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `NIELS_WORDS`.
        while i < NIELS_WORDS {
            words[i] = coordinates[i / WORDS][i % WORDS];
            i += 1;
        }
        words
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `niels_from_words_spec` proves every index in range"
    )]
    pub(crate) const fn from_words(words: &[u64; NIELS_WORDS]) -> Self {
        let mut coordinates = [[0u64; WORDS]; 3];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `NIELS_WORDS`.
        while i < NIELS_WORDS {
            coordinates[i / WORDS][i % WORDS] = words[i];
            i += 1;
        }
        Self {
            y_plus_x: FieldElement::from_words(&coordinates[0]),
            y_minus_x: FieldElement::from_words(&coordinates[1]),
            xy2d: FieldElement::from_words(&coordinates[2]),
        }
    }
}

pub(crate) static BASE_TABLE: [[[u64; NIELS_WORDS]; ROW_ENTRIES]; BASE_ROWS] = base_table();

pub(crate) static ODD_MULTIPLES: [AffineNiels; ODD_ENTRIES] = odd_multiples();

#[expect(clippy::cast_possible_truncation, reason = "one octet of a limb")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `from_limbs_spec` proves every index in range"
)]
const fn from_limbs(limbs: &[u64; 4]) -> FieldElement {
    let mut bytes = [0u8; FIELD_BYTES];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
    while i < FIELD_BYTES {
        bytes[i] = (limbs[i / 8] >> (8 * (i % 8))) as u8;
        i += 1;
    }
    let element = FieldElement::from_bytes(&bytes);
    let canonical = element.to_bytes();
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
    while i < FIELD_BYTES {
        assert!(canonical[i] == bytes[i], "a coordinate below p");
        i += 1;
    }
    element
}

const fn niels(point: &[[u64; 4]; 2]) -> AffineNiels {
    let x = from_limbs(&point[0]);
    let y = from_limbs(&point[1]);
    let xx = x.square();
    let yy = y.square();
    assert!(
        yy.sub(&xx)
            .eq_vartime(&FieldElement::ONE.add(&D.mul(&xx).mul(&yy))),
        "every entry is on the curve"
    );
    AffineNiels {
        y_plus_x: y.add(&x),
        y_minus_x: y.sub(&x),
        xy2d: x.mul(&y).mul(&D2),
    }
}

#[expect(
    clippy::large_stack_arrays,
    reason = "the table is built by the compiler, for the static, and never on a stack"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `base_table_spec` proves every index in range"
)]
const fn base_table() -> [[[u64; NIELS_WORDS]; ROW_ENTRIES]; BASE_ROWS] {
    let mut table = [[[0u64; NIELS_WORDS]; ROW_ENTRIES]; BASE_ROWS];
    let mut row = 0;
    // Bound: `row` rises by one each pass and stops at `BASE_ROWS`.
    while row < BASE_ROWS {
        let mut entry = 0;
        // Bound: `entry` rises by one each pass and stops at `ROW_ENTRIES`.
        while entry < ROW_ENTRIES {
            table[row][entry] = niels(&data::BASE_POINTS[row][entry]).words();
            entry += 1;
        }
        row += 1;
    }
    table
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `odd_multiples_spec` proves every index in range"
)]
const fn odd_multiples() -> [AffineNiels; ODD_ENTRIES] {
    let mut table = [AffineNiels::IDENTITY; ODD_ENTRIES];
    let mut entry = 0;
    // Bound: `entry` rises by one each pass and stops at `ODD_ENTRIES`.
    while entry < ODD_ENTRIES {
        table[entry] = niels(&data::ODD_POINTS[entry]);
        entry += 1;
    }
    table
}
