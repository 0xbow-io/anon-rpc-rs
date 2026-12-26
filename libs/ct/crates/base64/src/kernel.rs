pub(crate) const PAD: u8 = b'=';

#[expect(
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "the arithmetic shift spreads the top bit, which the casts keep"
)]
#[inline]
pub(crate) const fn at_least(value: u8, bound: u8) -> u8 {
    (((bound - 1).wrapping_sub(value) as i8) >> 7) as u8
}

#[inline]
pub(crate) const fn symbol_of(value: u8, s62: u8, s63: u8) -> u8 {
    let value = value & 0x3f;
    0x41u8
        .wrapping_add(value)
        .wrapping_add(at_least(value, 26) & 6)
        .wrapping_add(at_least(value, 52) & 0xb5)
        .wrapping_add(at_least(value, 62) & s62.wrapping_sub(0x3a))
        .wrapping_add(at_least(value, 63) & s63.wrapping_sub(s62).wrapping_sub(1))
}

#[cfg(feature = "alloc")]
#[inline]
fn in_register(word: u16) -> u16 {
    if cfg!(target_arch = "aarch64") {
        (ct_choice::hide(u64::from(word)) & 0xffff) as u16
    } else {
        word
    }
}

#[cfg(feature = "alloc")]
#[inline]
pub(crate) const fn in_range(symbol: u16, low: u16, high: u16) -> u16 {
    ((low - 1).wrapping_sub(symbol) & symbol.wrapping_sub(high + 1)) >> 8
}

#[cfg(feature = "alloc")]
#[inline]
pub(crate) const fn value_of(symbol: u8, s62: u8, s63: u8) -> u16 {
    let symbol = symbol as u16;
    let (s62, s63) = (s62 as u16, s63 as u16);
    let capital = in_range(symbol, 0x41, 0x5a) & symbol.wrapping_sub(0x40);
    let small = in_range(symbol, 0x61, 0x7a) & symbol.wrapping_sub(0x46);
    let decimal = in_range(symbol, 0x30, 0x39) & symbol.wrapping_add(5);
    let extra = (in_range(symbol, s62, s62) & 63) | (in_range(symbol, s63, s63) & 64);
    (capital | small | decimal | extra).wrapping_sub(1)
}

#[cfg(feature = "alloc")]
#[inline]
const fn low_byte(word: u16) -> u8 {
    (word & 0xff) as u8
}

pub(crate) const CHUNK_BLOCKS: usize = 16;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `encode_chunk_spec` proves every index in range"
)]
#[inline]
pub(crate) fn encode_chunk(input: &[u8], text: &mut [u8], s62: u8, s63: u8) {
    assert!(
        input.len() == 3 * CHUNK_BLOCKS && text.len() == 4 * CHUNK_BLOCKS,
        "a chunk of whole blocks"
    );
    let mut block = 0;
    // Bound: `block` counts up to `CHUNK_BLOCKS`.
    while block < CHUNK_BLOCKS {
        let first = input[3 * block];
        let second = input[3 * block + 1];
        let third = input[3 * block + 2];
        text[4 * block] = symbol_of(first >> 2, s62, s63);
        text[4 * block + 1] = symbol_of((first << 4) | (second >> 4), s62, s63);
        text[4 * block + 2] = symbol_of((second << 2) | (third >> 6), s62, s63);
        text[4 * block + 3] = symbol_of(third, s62, s63);
        block += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `encode_whole_spec` proves every index in range"
)]
#[inline(never)]
pub(crate) fn encode_whole(input: &[u8], text: &mut [u8], s62: u8, s63: u8) {
    let chunks = input.len() / (3 * CHUNK_BLOCKS);
    assert!(
        input.len() == 3 * CHUNK_BLOCKS * chunks && text.len() == 4 * CHUNK_BLOCKS * chunks,
        "64 symbols for every 48 bytes"
    );
    let mut chunk = 0;
    // Bound: `chunk` counts up to `chunks`.
    while chunk < chunks {
        encode_chunk(
            &input[3 * CHUNK_BLOCKS * chunk..3 * CHUNK_BLOCKS * (chunk + 1)],
            &mut text[4 * CHUNK_BLOCKS * chunk..4 * CHUNK_BLOCKS * (chunk + 1)],
            s62,
            s63,
        );
        chunk += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `encode_last_spec` proves every index in range"
)]
#[inline]
pub(crate) fn encode_last(rest: &[u8], tail: &mut [u8], s62: u8, s63: u8) {
    assert!(rest.len() < 3 * CHUNK_BLOCKS, "fewer than 48 bytes");
    let symbols = (4 * rest.len()).div_ceil(3);
    assert!(symbols <= tail.len(), "room for the symbols");
    let mut bytes = [0u8; 3 * CHUNK_BLOCKS];
    bytes[..rest.len()].copy_from_slice(rest);
    let mut chunk = [0u8; 4 * CHUNK_BLOCKS];
    encode_whole(&bytes, &mut chunk, s62, s63);
    tail[..symbols].copy_from_slice(&chunk[..symbols]);
    let mut index = symbols;
    // Bound: `index` counts up to `tail.len()`.
    while index < tail.len() {
        tail[index] = PAD;
        index += 1;
    }
}

#[cfg(feature = "alloc")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_chunk_spec` proves every index in range"
)]
#[inline]
pub(crate) fn decode_chunk(symbols: &[u8], bytes: &mut [u8], s62: u8, s63: u8) -> u16 {
    assert!(
        symbols.len() == 4 * CHUNK_BLOCKS && bytes.len() == 3 * CHUNK_BLOCKS,
        "a chunk of whole blocks"
    );
    let mut words = [0u16; CHUNK_BLOCKS];
    let mut block = 0;
    // Bound: `block` counts up to `CHUNK_BLOCKS`.
    while block < CHUNK_BLOCKS {
        let a = value_of(symbols[4 * block], s62, s63);
        let b = value_of(symbols[4 * block + 1], s62, s63);
        let c = value_of(symbols[4 * block + 2], s62, s63);
        let d = value_of(symbols[4 * block + 3], s62, s63);
        words[block] = a | b | c | d;
        bytes[3 * block] = low_byte((a << 2) | (b >> 4));
        bytes[3 * block + 1] = low_byte((b << 4) | (c >> 2));
        bytes[3 * block + 2] = low_byte((c << 6) | d);
        block += 1;
    }
    let mut any = 0u16;
    let mut block = 0;
    // Bound: `block` counts up to `CHUNK_BLOCKS`.
    while block < CHUNK_BLOCKS {
        any |= in_register(words[block]);
        block += 1;
    }
    any
}

#[cfg(feature = "alloc")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_whole_spec` proves every index in range"
)]
#[inline(never)]
pub(crate) fn decode_whole(symbols: &[u8], bytes: &mut [u8], s62: u8, s63: u8) -> u16 {
    let chunks = symbols.len() / (4 * CHUNK_BLOCKS);
    assert!(
        symbols.len() == 4 * CHUNK_BLOCKS * chunks && bytes.len() == 3 * CHUNK_BLOCKS * chunks,
        "48 bytes for every 64 symbols"
    );
    let mut any = 0u16;
    let mut chunk = 0;
    // Bound: `chunk` counts up to `chunks`.
    while chunk < chunks {
        any |= decode_chunk(
            &symbols[4 * CHUNK_BLOCKS * chunk..4 * CHUNK_BLOCKS * (chunk + 1)],
            &mut bytes[3 * CHUNK_BLOCKS * chunk..3 * CHUNK_BLOCKS * (chunk + 1)],
            s62,
            s63,
        );
        chunk += 1;
    }
    (any >> 8) & 1
}

#[cfg(feature = "alloc")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_last_spec` proves every index in range"
)]
#[inline]
pub(crate) fn decode_last(rest: &[u8], tail: &mut [u8], s62: u8, s63: u8) -> u16 {
    assert!(
        rest.len() < 4 * CHUNK_BLOCKS && tail.len() == 3 * rest.len() / 4,
        "the bytes of fewer than 64 symbols"
    );
    let mut symbols = [b'A'; 4 * CHUNK_BLOCKS];
    symbols[..rest.len()].copy_from_slice(rest);
    let mut chunk = [0u8; 3 * CHUNK_BLOCKS];
    let invalid = decode_whole(&symbols, &mut chunk, s62, s63);
    tail.copy_from_slice(&chunk[..tail.len()]);
    let last = 3 * (rest.len() / 4);
    let mut extra = 0u8;
    let mut index = 0;
    // Bound: `index` counts up to the three bytes of a block.
    while index < 3 {
        if last + index >= tail.len() {
            extra |= chunk[last + index];
        }
        index += 1;
    }
    invalid | u16::from(extra != 0) | u16::from(rest.len() % 4 == 1)
}
