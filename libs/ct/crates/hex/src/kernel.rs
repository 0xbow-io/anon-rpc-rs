const INVALID: u16 = 0x100;

#[inline]
pub(crate) const fn digit_value(digit: u8, upper: u16) -> u16 {
    let byte = digit as u16;
    let decimal =
        ((0x2fu16.wrapping_sub(byte) & byte.wrapping_sub(0x3a)) >> 8) & byte.wrapping_sub(0x2f);
    let capital = ((0x40u16.wrapping_sub(byte) & byte.wrapping_sub(0x47)) >> 8)
        & byte.wrapping_sub(0x36)
        & upper;
    let small =
        ((0x60u16.wrapping_sub(byte) & byte.wrapping_sub(0x67)) >> 8) & byte.wrapping_sub(0x56);
    (decimal | capital | small).wrapping_sub(1)
}

#[inline]
pub(crate) const fn digit_of(nibble: u16, upper: bool) -> u8 {
    let gap = 0x27 ^ ((upper as u16) << 5);
    let letter = (9u16.wrapping_sub(nibble) >> 8) & gap;
    ((0x30 + nibble + letter) & 0xff) as u8
}

#[inline]
pub(crate) const fn ct_in_range(byte: u32, low: u32, high: u32) -> u32 {
    ((low - 1).wrapping_sub(byte) & byte.wrapping_sub(high + 1)) >> 31
}

#[inline]
pub(crate) fn ct_digit_value(digit: u8, upper: u32) -> u32 {
    let byte = u32::from(digit);
    let decimal = barrier(ct_in_range(byte, 0x30, 0x39));
    let capital = barrier(ct_in_range(byte, 0x41, 0x46) & upper);
    let small = barrier(ct_in_range(byte, 0x61, 0x66));
    let value = (decimal.wrapping_neg() & byte.wrapping_sub(0x30))
        | (capital.wrapping_neg() & byte.wrapping_sub(0x37))
        | (small.wrapping_neg() & byte.wrapping_sub(0x57));
    value | ((1 ^ (decimal | capital | small)) << 8)
}

#[inline]
pub(crate) fn ct_digit_of(nibble: u32, upper: bool) -> u8 {
    let gap = 0x27 ^ (u32::from(upper) << 5);
    let letter = barrier(9u32.wrapping_sub(nibble) >> 8) & gap;
    ((0x30 + nibble + letter) & 0xff) as u8
}

#[inline]
pub(crate) fn outside(digit: u8, fold: u8) -> u8 {
    let not_decimal = u8::from(digit.wrapping_sub(b'0') >= 10);
    let not_letter = u8::from((digit | fold).wrapping_sub(b'a') >= 6);
    not_decimal & not_letter
}

#[inline]
pub(crate) fn accepted_value(digit: u8) -> u8 {
    (digit & 0x0f) + 9 * (digit >> 6)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_pairs_spec` proves every index in range"
)]
#[inline]
pub(crate) fn decode_pairs(digits: &[u8], out: &mut [u8], fold: u8) -> u8 {
    assert!(digits.len() == 2 * out.len(), "two digits per byte");
    let mut flags = 0u8;
    let mut index = 0;
    // Bound: `index` counts up to `out.len()`.
    while index < out.len() {
        let high = digits[2 * index];
        let low = digits[2 * index + 1];
        flags |= outside(high, fold) | outside(low, fold);
        out[index] = (accepted_value(high) << 4) | accepted_value(low);
        index += 1;
    }
    flags
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `load_word_spec` proves every index in range"
)]
#[inline]
pub(crate) fn load_word(bytes: &[u8], at: usize) -> u64 {
    let word = &bytes[at..at + WORD];
    u64::from(word[0])
        + (u64::from(word[1]) << 8)
        + (u64::from(word[2]) << 16)
        + (u64::from(word[3]) << 24)
        + (u64::from(word[4]) << 32)
        + (u64::from(word[5]) << 40)
        + (u64::from(word[6]) << 48)
        + (u64::from(word[7]) << 56)
}

pub(crate) const WORD: usize = 8;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `ct_decode_pairs_spec` proves every index in range"
)]
#[inline]
pub(crate) fn ct_decode_pairs(digits: &[u8], out: &mut [u8], upper: u32) -> u32 {
    assert!(digits.len() == 2 * out.len(), "two digits per byte");
    let zero = barrier(0);
    let mut flags = 0u32;
    let mut at = 0;
    // Bound: `at` counts up to `digits.len()`, a word at a time.
    while at + WORD <= digits.len() {
        let word = ct_choice::hide(load_word(digits, at));
        let bytes = &mut out[at / 2..at / 2 + WORD / 2];
        let mut pair = 0;
        // Bound: `pair` counts up to the four pairs of digits in a word.
        while pair < WORD / 2 {
            let high = ct_digit_value(byte_of(word | u64::from(flags & zero), 2 * pair), upper);
            flags = barrier(flags | high);
            let low = ct_digit_value(byte_of(word | u64::from(flags & zero), 2 * pair + 1), upper);
            flags = barrier(flags | low);
            bytes[pair] = barrier_byte((high << 4) | low);
            pair += 1;
        }
        at += WORD;
    }
    let mut index = at / 2;
    // Bound: `index` counts up to `out.len()`, fewer than four bytes past the words.
    while index < out.len() {
        let high = ct_digit_value(
            barrier_byte(u32::from(digits[2 * index]) | (flags & zero)),
            upper,
        );
        flags = barrier(flags | high);
        let low = ct_digit_value(
            barrier_byte(u32::from(digits[2 * index + 1]) | (flags & zero)),
            upper,
        );
        flags = barrier(flags | low);
        out[index] = barrier_byte((high << 4) | low);
        index += 1;
    }
    flags
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `encode_pairs_spec` proves every index in range"
)]
#[inline]
pub(crate) fn encode_pairs(bytes: &[u8], out: &mut [u8], upper: bool) {
    assert!(out.len() == 2 * bytes.len(), "two digits per byte");
    let mut index = 0;
    // Bound: `index` counts up to `bytes.len()`.
    while index < bytes.len() {
        let byte = u16::from(bytes[index]);
        out[2 * index] = digit_of(byte >> 4, upper);
        out[2 * index + 1] = digit_of(byte & 0x0f, upper);
        index += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `ct_encode_pairs_spec` proves every index in range"
)]
#[inline]
pub(crate) fn ct_encode_pairs(bytes: &[u8], out: &mut [u8], upper: bool) {
    assert!(out.len() == 2 * bytes.len(), "two digits per byte");
    let mut at = 0;
    // Bound: `at` counts up to `bytes.len()`, a word at a time.
    while at + WORD <= bytes.len() {
        let word = ct_choice::hide(load_word(bytes, at));
        let digits = &mut out[2 * at..2 * (at + WORD)];
        let mut index = 0;
        // Bound: `index` counts up to the eight bytes of a word.
        while index < WORD {
            let byte = u32::from(byte_of(word, index));
            digits[2 * index] = barrier_byte(u32::from(ct_digit_of(byte >> 4, upper)));
            digits[2 * index + 1] = barrier_byte(u32::from(ct_digit_of(byte & 0x0f, upper)));
            index += 1;
        }
        at += WORD;
    }
    let mut index = at;
    // Bound: `index` counts up to `bytes.len()`, fewer than eight bytes past the words.
    while index < bytes.len() {
        let byte = barrier(u32::from(bytes[index]));
        out[2 * index] = barrier_byte(u32::from(ct_digit_of(byte >> 4, upper)));
        out[2 * index + 1] = barrier_byte(u32::from(ct_digit_of(byte & 0x0f, upper)));
        index += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `first_outside_spec` proves every index in range"
)]
#[inline]
pub(crate) fn first_outside(digits: &[u8], upper: u16) -> usize {
    let mut index = 0;
    // Bound: `index` counts up to `digits.len()`.
    while index < digits.len() {
        if digit_value(digits[index], upper) >= INVALID {
            return index;
        }
        index += 1;
    }
    index
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `scan_spec` proves every index in range"
)]
#[inline]
pub(crate) fn scan(digits: &[u8], fold: u8) -> u8 {
    let mut flags = 0u8;
    let mut index = 0;
    // Bound: `index` counts up to `digits.len()`.
    while index < digits.len() {
        flags |= outside(digits[index], fold);
        index += 1;
    }
    flags
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `mask_bytes_spec` proves every index in range"
)]
#[inline]
pub(crate) fn mask_bytes(out: &mut [u8], keep: u32) {
    let mut index = 0;
    // Bound: `index` counts up to `out.len()`.
    while index < out.len() {
        out[index] = (u32::from(out[index]) & barrier(keep) & 0xff) as u8;
        index += 1;
    }
}

#[inline]
fn barrier(word: u32) -> u32 {
    (ct_choice::hide(u64::from(word)) & 0xffff_ffff) as u32
}

#[inline]
fn byte_of(word: u64, index: usize) -> u8 {
    (ct_choice::hide(word >> (8 * index)) & 0xff) as u8
}

#[inline]
fn barrier_byte(word: u32) -> u8 {
    (barrier(word) & 0xff) as u8
}
