use ct_choice::hide;
use ct_wipe::Wipe;
use ecc_field::{Choice, dit};

use crate::base_table::{
    AffineNiels, BASE_ROWS, BASE_TABLE, DIGIT_BITS, NIELS_WORDS, ODD_MULTIPLES, ROW_ENTRIES,
};
use crate::field::{FIELD_BYTES, FieldElement, Sum};

pub(crate) const D: FieldElement = FieldElement::from_bytes(&[
    0xa3, 0x78, 0x59, 0x13, 0xca, 0x4d, 0xeb, 0x75, 0xab, 0xd8, 0x41, 0x41, 0x4d, 0x0a, 0x70, 0x00,
    0x98, 0xe8, 0x79, 0x77, 0x79, 0x40, 0xc7, 0x8c, 0x73, 0xfe, 0x6f, 0x2b, 0xee, 0x6c, 0x03, 0x52,
]);

pub(crate) const D2: FieldElement = FieldElement::from_bytes(&[
    0x59, 0xf1, 0xb2, 0x26, 0x94, 0x9b, 0xd6, 0xeb, 0x56, 0xb1, 0x83, 0x82, 0x9a, 0x14, 0xe0, 0x00,
    0x30, 0xd1, 0xf3, 0xee, 0xf2, 0x80, 0x8e, 0x19, 0xe7, 0xfc, 0xdf, 0x56, 0xdc, 0xd9, 0x06, 0x24,
]);

const GX: FieldElement = FieldElement::from_bytes(&[
    0x1a, 0xd5, 0x25, 0x8f, 0x60, 0x2d, 0x56, 0xc9, 0xb2, 0xa7, 0x25, 0x95, 0x60, 0xc7, 0x2c, 0x69,
    0x5c, 0xdc, 0xd6, 0xfd, 0x31, 0xe2, 0xa4, 0xc0, 0xfe, 0x53, 0x6e, 0xcd, 0xd3, 0x36, 0x69, 0x21,
]);

const GY: FieldElement = FieldElement::from_bytes(&[
    0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
]);

const _: () = assert!(D2.eq_vartime(&D.add(&D)), "D2 is 2d");
const _: () = assert!(
    GY.square()
        .sub(&GX.square())
        .eq_vartime(&FieldElement::ONE.add(&D.mul(&GX.square()).mul(&GY.square()))),
    "G is on the curve"
);

const COFACTOR_DOUBLINGS: usize = 3;

const WINDOW_BITS: usize = 4;
const WINDOWS: usize = 256 / WINDOW_BITS;
const SIGNED_ENTRIES: usize = 1 << (WINDOW_BITS - 1);
const DIGIT_OFFSET: u8 = 1 << (WINDOW_BITS - 1);

#[derive(Clone, Copy)]
pub struct EdwardsPoint {
    x: FieldElement,
    y: FieldElement,
    z: FieldElement,
    t: FieldElement,
}

impl core::fmt::Debug for EdwardsPoint {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("EdwardsPoint(..)")
    }
}

#[derive(Clone, Copy)]
struct Completed {
    e: Sum,
    f: Sum,
    g: Sum,
    h: Sum,
}

impl Completed {
    #[inline]
    const fn new(
        aa: &FieldElement,
        bb: &FieldElement,
        cc: &FieldElement,
        dd: &FieldElement,
    ) -> Self {
        Self {
            e: bb.sub_for_mul(aa),
            f: dd.sub_for_mul(cc),
            g: dd.add_for_mul(cc),
            h: bb.add_for_mul(aa),
        }
    }

    #[inline]
    const fn extended(&self) -> EdwardsPoint {
        EdwardsPoint {
            x: self.e.mul_sum(&self.f),
            y: self.g.mul_sum(&self.h),
            z: self.g.mul_sum(&self.f),
            t: self.h.mul_sum(&self.e),
        }
    }

    #[inline]
    const fn projective(&self) -> EdwardsPoint {
        EdwardsPoint {
            x: self.e.mul_sum(&self.f),
            y: self.g.mul_sum(&self.h),
            z: self.g.mul_sum(&self.f),
            t: FieldElement::ZERO,
        }
    }
}

#[derive(Clone, Copy)]
struct ProjectiveNiels {
    y_plus_x: FieldElement,
    y_minus_x: FieldElement,
    z: FieldElement,
    t2d: FieldElement,
}

impl ProjectiveNiels {
    const IDENTITY: Self = Self {
        y_plus_x: FieldElement::ONE,
        y_minus_x: FieldElement::ONE,
        z: FieldElement::ONE,
        t2d: FieldElement::ZERO,
    };

    const fn select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            y_plus_x: FieldElement::select(&a.y_plus_x, &b.y_plus_x, choice),
            y_minus_x: FieldElement::select(&a.y_minus_x, &b.y_minus_x, choice),
            z: FieldElement::select(&a.z, &b.z, choice),
            t2d: FieldElement::select(&a.t2d, &b.t2d, choice),
        }
    }

    const fn neg(&self) -> Self {
        Self {
            y_plus_x: self.y_minus_x,
            y_minus_x: self.y_plus_x,
            z: self.z,
            t2d: self.t2d.neg(),
        }
    }

    const fn projective(&self) -> EdwardsPoint {
        EdwardsPoint {
            x: self.y_plus_x.sub(&self.y_minus_x),
            y: self.y_plus_x.add(&self.y_minus_x),
            z: self.z.add(&self.z),
            t: FieldElement::ZERO,
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `same_octets_spec` proves every index in range"
)]
const fn same_octets(a: &[u8; FIELD_BYTES], b: &[u8; FIELD_BYTES]) -> bool {
    let mut differences = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
    while i < FIELD_BYTES {
        differences |= a[i] ^ b[i];
        i += 1;
    }
    differences == 0
}

impl EdwardsPoint {
    pub const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
        z: FieldElement::ONE,
        t: FieldElement::ZERO,
    };

    pub const BASE: Self = Self {
        x: GX,
        y: GY,
        z: FieldElement::ONE,
        t: GX.mul(&GY),
    };

    #[must_use]
    pub const fn add(&self, other: &Self) -> Self {
        let aa = self
            .y
            .sub_for_mul(&self.x)
            .mul_sum(&other.y.sub_for_mul(&other.x));
        let bb = self
            .y
            .add_for_mul(&self.x)
            .mul_sum(&other.y.add_for_mul(&other.x));
        let cc = self.t.mul(&D2).mul(&other.t);
        let zz = self.z.mul(&other.z);
        Completed::new(&aa, &bb, &cc, &zz.add(&zz)).extended()
    }

    #[inline]
    const fn add_affine(&self, q: &AffineNiels) -> Self {
        self.add_affine_completed(q).extended()
    }

    #[inline]
    const fn add_affine_completed(&self, q: &AffineNiels) -> Completed {
        let aa = self.y.sub_for_mul(&self.x).mul(&q.y_minus_x);
        let bb = self.y.add_for_mul(&self.x).mul(&q.y_plus_x);
        let cc = self.t.mul(&q.xy2d);
        let dd = self.z.add(&self.z);
        Completed::new(&aa, &bb, &cc, &dd)
    }

    const fn add_niels_completed(&self, q: &ProjectiveNiels) -> Completed {
        let aa = self.y.sub_for_mul(&self.x).mul(&q.y_minus_x);
        let bb = self.y.add_for_mul(&self.x).mul(&q.y_plus_x);
        let cc = self.t.mul(&q.t2d);
        let zz = self.z.mul(&q.z);
        Completed::new(&aa, &bb, &cc, &zz.add(&zz))
    }

    const fn niels(&self) -> ProjectiveNiels {
        ProjectiveNiels {
            y_plus_x: self.y.add(&self.x),
            y_minus_x: self.y.sub(&self.x),
            z: self.z,
            t2d: self.t.mul(&D2),
        }
    }

    #[inline]
    const fn double_completed(&self) -> Completed {
        let aa = self.x.square();
        let bb = self.y.square();
        let zz = self.z.square();
        let cc = zz.add(&zz);
        let hh = aa.add(&bb);
        let ee = self.x.add_for_mul(&self.y).square().sub_for_mul(&hh);
        let gg = bb.sub(&aa);
        let ff = cc.sub_for_mul(&gg);
        Completed {
            e: ee,
            f: ff,
            g: Sum::of(&gg),
            h: Sum::of(&hh),
        }
    }

    #[must_use]
    pub const fn double(&self) -> Self {
        self.double_completed().extended()
    }

    #[must_use]
    pub const fn neg(&self) -> Self {
        Self {
            x: self.x.neg(),
            y: self.y,
            z: self.z,
            t: self.t.neg(),
        }
    }

    #[must_use]
    pub const fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    #[must_use]
    pub fn is_identity(&self) -> Choice {
        self.x.is_zero().and(self.y.ct_eq(&self.z))
    }

    #[must_use]
    pub fn is_small_order(&self) -> Choice {
        self.mul_by_cofactor().is_identity()
    }

    #[must_use]
    pub const fn mul_by_cofactor(&self) -> Self {
        let mut out = *self;
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `COFACTOR_DOUBLINGS`.
        while i < COFACTOR_DOUBLINGS {
            out = out.double();
            i += 1;
        }
        out
    }

    #[must_use]
    pub fn ct_eq(&self, other: &Self) -> Choice {
        let x = self.x.mul(&other.z).ct_eq(&other.x.mul(&self.z));
        let y = self.y.mul(&other.z).ct_eq(&other.y.mul(&self.z));
        x.and(y)
    }

    #[must_use]
    pub const fn select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            x: FieldElement::select(&a.x, &b.x, choice),
            y: FieldElement::select(&a.y, &b.y, choice),
            z: FieldElement::select(&a.z, &b.z, choice),
            t: FieldElement::select(&a.t, &b.t, choice),
        }
    }

    pub(crate) fn affine(&self) -> (FieldElement, FieldElement) {
        let z_inv = self.z.invert();
        (self.x.mul(&z_inv), self.y.mul(&z_inv))
    }

    #[must_use]
    pub fn to_montgomery(&self) -> [u8; FIELD_BYTES] {
        self.z
            .add(&self.y)
            .mul(&self.z.sub(&self.y).invert())
            .to_bytes()
    }

    #[must_use]
    pub fn compress(&self) -> [u8; FIELD_BYTES] {
        let (x, y) = self.affine();
        let mut out = y.to_bytes();
        out[FIELD_BYTES - 1] |= ((x.is_negative().mask() & 1) as u8) << 7;
        out
    }

    #[must_use]
    pub fn decompress(bytes: &[u8; FIELD_BYTES], strict: bool) -> Option<Self> {
        let y = FieldElement::from_bytes(bytes);
        let sign = bytes[FIELD_BYTES - 1] >> 7;
        if strict {
            let mut canonical = *bytes;
            canonical[FIELD_BYTES - 1] &= 0x7f;
            if !same_octets(&y.to_bytes(), &canonical) {
                return None;
            }
        }
        let yy = y.square();
        let u = yy.sub(&FieldElement::ONE);
        let v = D.mul(&yy).add(&FieldElement::ONE);
        let (root, is_square) = FieldElement::sqrt_ratio(&u, &v);
        if !is_square.to_bool() {
            return None;
        }
        if strict && root.is_zero().to_bool() && sign == 1 {
            return None;
        }
        let flip = Choice::from_bit(u64::from(sign ^ (root.is_negative().mask() & 1) as u8));
        let x = FieldElement::select(&root, &root.neg(), flip);
        Some(Self {
            x,
            y,
            z: FieldElement::ONE,
            t: x.mul(&y),
        })
    }

    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `mul_spec` proves every index in range"
    )]
    pub fn mul(&self, k: &[u8; 32]) -> Self {
        let _dit = dit::Guard::set();
        let table = signed_multiples(self);
        let (mut offset, carry) = offset_scalar(k);
        let mut acc = Self::select(&Self::IDENTITY, self, Choice::from_bit(carry));
        let mut window = WINDOWS;
        // Bound: `window` falls by one each pass and stops at 0.
        while window > 0 {
            window -= 1;
            let step = acc.double_completed().projective().double_completed();
            let step = step.projective().double_completed().projective();
            let nibble = (hide(u64::from(offset[window / 2])) >> (4 * (window % 2))) & 0x0f;
            let added = step
                .double_completed()
                .extended()
                .add_niels_completed(&signed_lookup(&table, nibble));
            acc = if window == 0 {
                added.extended()
            } else {
                added.projective()
            };
        }
        offset.wipe();
        acc
    }
}

impl EdwardsPoint {
    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `mul_base_pt_spec` proves every index in range"
    )]
    pub fn mul_base(k: &[u8; 32]) -> Self {
        let _dit = dit::Guard::set();
        let mut stored = stored_digits(k);
        let mut acc = Self::IDENTITY;
        let mut row = 0;
        // Bound: `row` rises by one each pass and stops at `BASE_ROWS`.
        while row < BASE_ROWS {
            let biased = (stored[row] ^ position_bits(row)) & DIGIT_MASK;
            let signed = biased.wrapping_sub(DIGIT_BIAS);
            let negative = signed >> 63;
            let magnitude = (signed ^ negative.wrapping_neg()).wrapping_add(negative);
            acc = acc.add_affine(&row_lookup(
                &BASE_TABLE[row],
                magnitude,
                Choice::from_bit(negative),
            ));
            row += 1;
        }
        stored.wipe();
        acc
    }
}

impl EdwardsPoint {
    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `mul_base_double_vartime_pt_spec` proves every index in range"
    )]
    #[doc(hidden)]
    pub fn mul_base_double_vartime(a: &[u8; 32], point: &Self, b: &[u8; 32]) -> Self {
        let a_naf = non_adjacent_form(a, POINT_NAF_WIDTH);
        let b_naf = non_adjacent_form(b, BASE_NAF_WIDTH);
        let doubled = point.double().niels();
        let mut odd = [point.niels(); POINT_ODD_ENTRIES];
        let mut multiple = *point;
        let mut entry = 1;
        // Bound: `entry` rises by one each pass and stops at `POINT_ODD_ENTRIES`.
        while entry < POINT_ODD_ENTRIES {
            multiple = multiple.add_niels_completed(&doubled).extended();
            odd[entry] = multiple.niels();
            entry += 1;
        }
        let mut top = NAF_DIGITS;
        // Bound: `top` falls by one each pass and stops at 0.
        while top > 0 && a_naf[top - 1] == 0 && b_naf[top - 1] == 0 {
            top -= 1;
        }
        let mut acc = Self::IDENTITY;
        // Bound: `top` falls by one each pass and stops at 0.
        while top > 0 {
            top -= 1;
            let mut step = acc.double_completed();
            let digit = a_naf[top];
            if digit != 0 {
                let entry = odd[digit.unsigned_abs() as usize / 2];
                let q = if digit > 0 { entry } else { entry.neg() };
                step = step.extended().add_niels_completed(&q);
            }
            let digit = b_naf[top];
            if digit != 0 {
                let entry = ODD_MULTIPLES[digit.unsigned_abs() as usize / 2];
                let q = if digit > 0 { entry } else { entry.neg() };
                step = step.extended().add_affine_completed(&q);
            }
            acc = if top == 0 {
                step.extended()
            } else {
                step.projective()
            };
        }
        acc
    }
}

const POINT_NAF_WIDTH: u32 = 5;
const POINT_ODD_ENTRIES: usize = 1 << (POINT_NAF_WIDTH - 2);
const BASE_NAF_WIDTH: u32 = 8;
const NAF_DIGITS: usize = 256;
const NAF_LIMBS: usize = 5;

#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    reason = "a window below 2^w, at most 2^8, as a signed digit"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `naf_spec` proves every index in range"
)]
const fn non_adjacent_form(k: &[u8; 32], width: u32) -> [i8; NAF_DIGITS] {
    let mut limbs = [0u64; NAF_LIMBS];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `32`.
    while i < 32 {
        limbs[i / 8] |= (k[i] as u64) << (8 * (i % 8));
        i += 1;
    }
    let window_mask = (1u64 << width) - 1;
    let half = 1u64 << (width - 1);
    let mut naf = [0i8; NAF_DIGITS];
    let mut carry = 0u64;
    let mut position = 0;
    // Bound: `position` rises by one or by `width` each pass and stops at `NAF_DIGITS`.
    while position < NAF_DIGITS {
        let limb = position / 64;
        let bit = position % 64;
        let bits = if bit + width as usize <= 64 {
            limbs[limb] >> bit
        } else {
            (limbs[limb] >> bit) | (limbs[limb + 1] << (64 - bit))
        };
        let window = carry + (bits & window_mask);
        if window & 1 == 0 {
            position += 1;
            continue;
        }
        if window < half {
            carry = 0;
            naf[position] = window as i8;
        } else {
            carry = 1;
            naf[position] = (window as i64 - (1i64 << width)) as i8;
        }
        position += width as usize;
    }
    naf
}

const fn position_bits(i: usize) -> u64 {
    ((i as u64) + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) & !DIGIT_MASK
}

const DIGIT_MASK: u64 = 0xff;
const DIGIT_BIAS: u64 = 1 << (DIGIT_BITS - 1);
const SCALAR_WORDS: usize = 4;

#[expect(
    clippy::cast_possible_truncation,
    reason = "the low 64 bits of the window buffer"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `stored_digits_spec` proves every index in range"
)]
fn stored_digits(k: &[u8; 32]) -> [u64; BASE_ROWS] {
    let mut stored = [0u64; BASE_ROWS];
    let mut buffer = 0u128;
    let mut buffered = 0;
    let mut next = 0;
    let mut carry = 0u64;
    let mut digit = 0;
    // Bound: `digit` rises by one each pass and stops at `BASE_ROWS - 1`.
    while digit < BASE_ROWS - 1 {
        if buffered < DIGIT_BITS {
            let mut word = [0u8; 8];
            word.copy_from_slice(&k[8 * next..8 * next + 8]);
            buffer |= u128::from(hide(u64::from_le_bytes(word))) << buffered;
            buffered += 64;
            next += 1;
        }
        let unsigned = (buffer as u64 & ((1 << DIGIT_BITS) - 1)) + carry;
        buffer >>= DIGIT_BITS;
        buffered -= DIGIT_BITS;
        carry = (unsigned + DIGIT_BIAS) >> DIGIT_BITS;
        #[cfg(any(feature = "sim", feature = "fuzz"))]
        assert!(
            unsigned <= 2 * DIGIT_BIAS && carry == u64::from(unsigned >= DIGIT_BIAS),
            "a window and its carry are at most 2 DIGIT_BIAS, and carry from DIGIT_BIAS up"
        );
        let biased = unsigned + DIGIT_BIAS - (carry << DIGIT_BITS);
        stored[digit] = hide(biased | position_bits(digit));
        digit += 1;
    }
    assert!(
        next == SCALAR_WORDS && buffered < DIGIT_BITS,
        "every bit of k read once"
    );
    let top = buffer as u64 + carry + DIGIT_BIAS;
    stored[BASE_ROWS - 1] = hide(top | position_bits(BASE_ROWS - 1));
    stored
}

const IDENTITY_WORDS: [u64; NIELS_WORDS] = AffineNiels::IDENTITY.words();

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `row_lookup_spec` proves every index in range"
)]
fn row_lookup(
    row: &[[u64; NIELS_WORDS]; ROW_ENTRIES],
    magnitude: u64,
    negative: Choice,
) -> AffineNiels {
    let zero = Choice::from_eq(0, magnitude).mask();
    let mut words = [0u64; NIELS_WORDS];
    let mut word = 0;
    // Bound: `word` rises by one each pass and stops at `NIELS_WORDS`.
    while word < NIELS_WORDS {
        words[word] = zero & IDENTITY_WORDS[word];
        word += 1;
    }
    let mut entry = 0;
    // Bound: `entry` rises by one each pass and stops at `ROW_ENTRIES`.
    while entry < ROW_ENTRIES {
        let hit = Choice::from_eq(entry as u64 + 1, magnitude).mask();
        let mut word = 0;
        // Bound: `word` rises by one each pass and stops at `NIELS_WORDS`.
        while word < NIELS_WORDS {
            words[word] |= hit & row[entry][word];
            word += 1;
        }
        entry += 1;
    }
    let out = AffineNiels::from_words(&words);
    AffineNiels::select(&out, &out.neg(), negative)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `offset_scalar_spec` proves every index in range"
)]
fn offset_scalar(k: &[u8; 32]) -> ([u8; 32], u64) {
    let mut out = [0u8; 32];
    let mut carry = 0u16;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at 32.
    while i < 32 {
        let sum = u16::from(hide(u64::from(k[i])).to_le_bytes()[0]) + 0x88 + carry;
        out[i] = sum.to_le_bytes()[0];
        carry = sum >> 8;
        i += 1;
    }
    (out, u64::from(carry))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `signed_multiples_spec` proves every index in range"
)]
const fn signed_multiples(point: &EdwardsPoint) -> [ProjectiveNiels; SIGNED_ENTRIES] {
    let single = point.niels();
    let mut table = [single; SIGNED_ENTRIES];
    let mut multiple = *point;
    let mut entry = 1;
    // Bound: `entry` rises by one each pass and stops at `SIGNED_ENTRIES`.
    while entry < SIGNED_ENTRIES {
        multiple = if entry % 2 == 1 {
            table[entry / 2].projective().double()
        } else {
            multiple.add_niels_completed(&single).extended()
        };
        table[entry] = multiple.niels();
        entry += 1;
    }
    table
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `signed_lookup_spec` proves every index in range"
)]
fn signed_lookup(table: &[ProjectiveNiels; SIGNED_ENTRIES], nibble: u64) -> ProjectiveNiels {
    let negative = Choice::from_bit(((nibble >> (WINDOW_BITS - 1)) & 1) ^ 1);
    let magnitude = (nibble ^ (negative.mask() & 0x0f))
        .wrapping_add(negative.mask() & 1)
        .wrapping_sub(u64::from(DIGIT_OFFSET))
        & 0x0f;
    let mut out = ProjectiveNiels::IDENTITY;
    let mut entry = 0;
    // Bound: `entry` rises by one each pass and stops at `SIGNED_ENTRIES`.
    while entry < SIGNED_ENTRIES {
        let hit = Choice::from_eq(entry as u64 + 1, magnitude);
        out = ProjectiveNiels::select(&out, &table[entry], hit);
        entry += 1;
    }
    ProjectiveNiels::select(&out, &out.neg(), negative)
}
