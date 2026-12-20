use ct_hex::{Alphabet, Case};

const BYTES_PER_PASS: usize = 64;
const DIGITS_PER_PASS: usize = 2 * BYTES_PER_PASS;

pub fn push(out: &mut String, bytes: &[u8]) {
    let mut digits = [0_u8; DIGITS_PER_PASS];
    out.reserve(2 * bytes.len());
    for chunk in bytes.chunks(BYTES_PER_PASS) {
        let room = digits.get_mut(..2 * chunk.len()).unwrap_or_default();
        if let Ok(text) = ct_hex::encode_to_str(chunk, room, Case::Lower) {
            out.push_str(text);
        }
    }
}

pub fn push_prefixed(out: &mut String, bytes: &[u8]) {
    out.push_str("0x");
    push(out, bytes);
}

pub fn prefixed(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(2 + 2 * bytes.len());
    push_prefixed(&mut out, bytes);
    assert_eq!(out.len(), 2 + 2 * bytes.len(), "two digits per byte");
    out
}

const INVALID: u8 = 0xff;

const fn nibble_of(digit: u8) -> u8 {
    let decimal = digit.wrapping_sub(b'0');
    let letter = (digit | 0x20).wrapping_sub(b'a');
    if decimal < 10 {
        decimal
    } else if letter < 6 {
        letter + 10
    } else {
        INVALID
    }
}

#[expect(
    clippy::indexing_slicing,
    clippy::cast_possible_truncation,
    reason = "a const block cannot call get_mut or From, and the index stays below 256"
)]
const NIBBLES: [u8; 256] = {
    let mut table = [INVALID; 256];
    let mut digit: usize = 0;
    // Bound: one pass per byte value.
    while digit < table.len() {
        table[digit] = nibble_of(digit as u8);
        digit += 1;
    }
    table
};

fn nibble(digit: u8) -> u8 {
    NIBBLES.get(usize::from(digit)).copied().unwrap_or(INVALID)
}

const LANES: u64 = 0x0101_0101_0101_0101;
const LANE_HIGH_BITS: u64 = 0x8080_8080_8080_8080;
const LOW_NIBBLES: u64 = 0x0f0f_0f0f_0f0f_0f0f;
const EVEN_BYTES: u64 = 0x00ff_00ff_00ff_00ff;
const DIGITS_PER_WORD: usize = 8;
const BYTES_PER_WORD: usize = DIGITS_PER_WORD / 2;

fn at_least(word: u64, low: u8) -> u64 {
    word.wrapping_add(u64::from(0x80 - low) * LANES) & LANE_HIGH_BITS
}

fn decode_word(digits: [u8; DIGITS_PER_WORD]) -> Option<[u8; BYTES_PER_WORD]> {
    let word = u64::from_le_bytes(digits);
    if word & LANE_HIGH_BITS != 0 {
        return None;
    }
    let decimal = at_least(word, b'0') & !at_least(word, b'9' + 1);
    let folded = word | (0x20 * LANES);
    let letter = at_least(folded, b'a') & !at_least(folded, b'f' + 1);
    if decimal | letter != LANE_HIGH_BITS {
        return None;
    }
    let nibbles = (word & LOW_NIBBLES) + (letter >> 7) * 9;
    let pairs = ((nibbles & EVEN_BYTES) << 4) | ((nibbles >> 8) & EVEN_BYTES);
    let packed = (pairs | (pairs >> 8)) & 0x0000_ffff_0000_ffff;
    let packed = (packed | (packed >> 16)) & 0xffff_ffff;
    u32::try_from(packed).ok().map(u32::to_le_bytes)
}

fn decode_pairs(out: &mut [u8], pairs: &[[u8; 2]]) -> bool {
    let mut invalid = 0_u8;
    for (byte, &[high, low]) in out.iter_mut().zip(pairs) {
        let (high, low) = (nibble(high), nibble(low));
        invalid |= high | low;
        *byte = high << 4 | low;
    }
    invalid & 0xf0 == 0
}

pub fn decode_prefixed(text: &str) -> Option<Vec<u8>> {
    let digits = text.strip_prefix("0x")?.as_bytes();
    if digits.len() % 2 != 0 {
        return None;
    }
    let mut out = vec![0_u8; digits.len() / 2];
    let (words, tail) = digits.as_chunks::<DIGITS_PER_WORD>();
    let (whole, rest) = out.as_chunks_mut::<BYTES_PER_WORD>();
    for (bytes, &word) in whole.iter_mut().zip(words) {
        *bytes = decode_word(word)?;
    }
    let (tail_pairs, odd) = tail.as_chunks::<2>();
    assert!(odd.is_empty(), "an even count of digits");
    decode_pairs(rest, tail_pairs).then_some(out)
}

pub fn decode_array<const N: usize>(text: &str) -> Option<[u8; N]> {
    let digits = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .unwrap_or(text);
    ct_hex::decode_array(digits.as_bytes(), Alphabet::Either).ok()
}
