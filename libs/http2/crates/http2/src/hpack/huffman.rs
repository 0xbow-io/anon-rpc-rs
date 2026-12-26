use alloc::vec::Vec;

pub(crate) const EOS: u16 = 256;
const EOS_CODE: u32 = 0x3fff_ffff;
const EOS_BITS: u8 = 30;

#[expect(
    clippy::unreadable_literal,
    reason = "the codes are RFC 7541 Appendix B's, written as its table writes them"
)]
const CODES: [u32; 256] = [
    0x1ff8, 0x7fffd8, 0xfffffe2, 0xfffffe3, 0xfffffe4, 0xfffffe5, 0xfffffe6, 0xfffffe7, 0xfffffe8,
    0xffffea, 0x3ffffffc, 0xfffffe9, 0xfffffea, 0x3ffffffd, 0xfffffeb, 0xfffffec, 0xfffffed,
    0xfffffee, 0xfffffef, 0xffffff0, 0xffffff1, 0xffffff2, 0x3ffffffe, 0xffffff3, 0xffffff4,
    0xffffff5, 0xffffff6, 0xffffff7, 0xffffff8, 0xffffff9, 0xffffffa, 0xffffffb, 0x14, 0x3f8,
    0x3f9, 0xffa, 0x1ff9, 0x15, 0xf8, 0x7fa, 0x3fa, 0x3fb, 0xf9, 0x7fb, 0xfa, 0x16, 0x17, 0x18,
    0x0, 0x1, 0x2, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x5c, 0xfb, 0x7ffc, 0x20, 0xffb,
    0x3fc, 0x1ffa, 0x21, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68,
    0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0xfc, 0x73, 0xfd, 0x1ffb, 0x7fff0,
    0x1ffc, 0x3ffc, 0x22, 0x7ffd, 0x3, 0x23, 0x4, 0x24, 0x5, 0x25, 0x26, 0x27, 0x6, 0x74, 0x75,
    0x28, 0x29, 0x2a, 0x7, 0x2b, 0x76, 0x2c, 0x8, 0x9, 0x2d, 0x77, 0x78, 0x79, 0x7a, 0x7b, 0x7ffe,
    0x7fc, 0x3ffd, 0x1ffd, 0xffffffc, 0xfffe6, 0x3fffd2, 0xfffe7, 0xfffe8, 0x3fffd3, 0x3fffd4,
    0x3fffd5, 0x7fffd9, 0x3fffd6, 0x7fffda, 0x7fffdb, 0x7fffdc, 0x7fffdd, 0x7fffde, 0xffffeb,
    0x7fffdf, 0xffffec, 0xffffed, 0x3fffd7, 0x7fffe0, 0xffffee, 0x7fffe1, 0x7fffe2, 0x7fffe3,
    0x7fffe4, 0x1fffdc, 0x3fffd8, 0x7fffe5, 0x3fffd9, 0x7fffe6, 0x7fffe7, 0xffffef, 0x3fffda,
    0x1fffdd, 0xfffe9, 0x3fffdb, 0x3fffdc, 0x7fffe8, 0x7fffe9, 0x1fffde, 0x7fffea, 0x3fffdd,
    0x3fffde, 0xfffff0, 0x1fffdf, 0x3fffdf, 0x7fffeb, 0x7fffec, 0x1fffe0, 0x1fffe1, 0x3fffe0,
    0x1fffe2, 0x7fffed, 0x3fffe1, 0x7fffee, 0x7fffef, 0xfffea, 0x3fffe2, 0x3fffe3, 0x3fffe4,
    0x7ffff0, 0x3fffe5, 0x3fffe6, 0x7ffff1, 0x3ffffe0, 0x3ffffe1, 0xfffeb, 0x7fff1, 0x3fffe7,
    0x7ffff2, 0x3fffe8, 0x1ffffec, 0x3ffffe2, 0x3ffffe3, 0x3ffffe4, 0x7ffffde, 0x7ffffdf,
    0x3ffffe5, 0xfffff1, 0x1ffffed, 0x7fff2, 0x1fffe3, 0x3ffffe6, 0x7ffffe0, 0x7ffffe1, 0x3ffffe7,
    0x7ffffe2, 0xfffff2, 0x1fffe4, 0x1fffe5, 0x3ffffe8, 0x3ffffe9, 0xffffffd, 0x7ffffe3, 0x7ffffe4,
    0x7ffffe5, 0xfffec, 0xfffff3, 0xfffed, 0x1fffe6, 0x3fffe9, 0x1fffe7, 0x1fffe8, 0x7ffff3,
    0x3fffea, 0x3fffeb, 0x1ffffee, 0x1ffffef, 0xfffff4, 0xfffff5, 0x3ffffea, 0x7ffff4, 0x3ffffeb,
    0x7ffffe6, 0x3ffffec, 0x3ffffed, 0x7ffffe7, 0x7ffffe8, 0x7ffffe9, 0x7ffffea, 0x7ffffeb,
    0xffffffe, 0x7ffffec, 0x7ffffed, 0x7ffffee, 0x7ffffef, 0x7fffff0, 0x3ffffee,
];

const BITS: [u8; 256] = [
    13, 23, 28, 28, 28, 28, 28, 28, 28, 24, 30, 28, 28, 30, 28, 28, 28, 28, 28, 28, 28, 28, 30, 28,
    28, 28, 28, 28, 28, 28, 28, 28, 6, 10, 10, 12, 13, 6, 8, 11, 10, 10, 8, 11, 8, 6, 6, 6, 5, 5,
    5, 6, 6, 6, 6, 6, 6, 6, 7, 8, 15, 6, 12, 10, 13, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8, 13, 19, 13, 14, 6, 15, 5, 6, 5, 6, 5, 6, 6, 6, 5, 7, 7, 6, 6,
    6, 5, 6, 7, 6, 5, 5, 6, 7, 7, 7, 7, 7, 15, 11, 14, 13, 28, 20, 22, 20, 20, 22, 22, 22, 23, 22,
    23, 23, 23, 23, 23, 24, 23, 24, 24, 22, 23, 24, 23, 23, 23, 23, 21, 22, 23, 22, 23, 23, 24, 22,
    21, 20, 22, 22, 23, 23, 21, 23, 22, 22, 24, 21, 22, 23, 23, 21, 21, 22, 21, 23, 22, 23, 23, 20,
    22, 22, 22, 23, 22, 22, 23, 26, 26, 20, 19, 22, 23, 22, 25, 26, 26, 26, 27, 27, 26, 24, 25, 19,
    21, 26, 27, 27, 26, 27, 24, 21, 21, 26, 26, 28, 27, 27, 27, 20, 24, 20, 21, 22, 21, 21, 23, 22,
    22, 25, 25, 24, 24, 26, 23, 26, 27, 26, 26, 27, 27, 27, 27, 27, 28, 27, 27, 27, 27, 27, 26,
];

const BITS_MIN: u32 = 5;
const BITS_MAX: u32 = EOS_BITS as u32;
const LENGTHS: usize = EOS_BITS as usize + 1;
const SYMBOLS: usize = 257;
const WINDOW_BITS: u32 = 32;
const PADDING_BITS_MAX: u32 = 7;

struct Canonical {
    limit: [u64; LENGTHS],
    first: [u32; LENGTHS],
    offset: [u16; LENGTHS],
    symbols: [u16; SYMBOLS],
}

#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation builds the table, so an index out of range fails the build"
)]
const fn code_of(symbol: usize) -> (u32, u32) {
    if symbol == EOS as usize {
        (EOS_CODE, EOS_BITS as u32)
    } else {
        (CODES[symbol], BITS[symbol] as u32)
    }
}

#[expect(
    clippy::indexing_slicing,
    clippy::cast_possible_truncation,
    reason = "const evaluation builds the table, so an index out of range fails the build, and 257 symbols fit u16"
)]
const fn canonical() -> Canonical {
    let mut table = Canonical {
        limit: [0; LENGTHS],
        first: [0; LENGTHS],
        offset: [0; LENGTHS],
        symbols: [0; SYMBOLS],
    };
    let mut placed: usize = 0;
    let mut bits = BITS_MIN;
    let mut previous_limit: u64 = 0;
    while bits <= BITS_MAX {
        let mut count: u32 = 0;
        let mut symbol = 0;
        table.offset[bits as usize] = placed as u16;
        // Bound: each turn takes one of the SYMBOLS symbols.
        while symbol < SYMBOLS {
            let (code, length) = code_of(symbol);
            if length == bits {
                if count == 0 {
                    table.first[bits as usize] = code;
                }
                assert!(
                    code == table.first[bits as usize] + count,
                    "the code is canonical: one length's codes follow in symbol order"
                );
                table.symbols[placed] = symbol as u16;
                placed += 1;
                count += 1;
            }
            symbol += 1;
        }
        let limit = if count == 0 {
            previous_limit
        } else {
            ((table.first[bits as usize] + count) as u64) << (WINDOW_BITS - bits)
        };
        assert!(
            limit >= previous_limit,
            "left-aligned codes grow with their length"
        );
        assert!(
            count == 0
                || (table.first[bits as usize] as u64) << (WINDOW_BITS - bits) == previous_limit,
            "the code is complete: no left-aligned gap between lengths"
        );
        table.limit[bits as usize] = limit;
        previous_limit = limit;
        bits += 1;
    }
    assert!(placed == SYMBOLS, "every symbol has a code");
    assert!(
        previous_limit == 1 << WINDOW_BITS,
        "the codes cover every window"
    );
    table
}

const CANONICAL: Canonical = canonical();

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HuffmanError {
    Padding,
    EndOfString,
}

pub(crate) fn decode(input: &[u8], out: &mut Vec<u8>) -> Result<(), HuffmanError> {
    let mut held: u64 = 0;
    let mut held_bits: u32 = 0;
    let mut bytes = input.iter();
    // Bound: each turn takes at least BITS_MIN of the input's bits or ends.
    loop {
        // Bound: each turn adds 8 bits to the 64-bit buffer, or the input ends.
        while held_bits <= u64::BITS - 8 {
            let Some(byte) = bytes.next() else {
                break;
            };
            held |= u64::from(*byte) << (u64::BITS - 8 - held_bits);
            held_bits += 8;
        }
        if held_bits == 0 {
            return Ok(());
        }
        if held_bits <= PADDING_BITS_MAX && held >> (u64::BITS - held_bits) == (1 << held_bits) - 1
        {
            return Ok(());
        }
        let high = u32::try_from(held >> WINDOW_BITS).unwrap_or(u32::MAX);
        let window = if held_bits < WINDOW_BITS {
            high | (u32::MAX >> held_bits)
        } else {
            high
        };
        let bits = length_of(window);
        if bits > held_bits {
            return Err(HuffmanError::Padding);
        }
        let symbol = symbol_of(window, bits);
        if symbol == EOS {
            return Err(HuffmanError::EndOfString);
        }
        out.push(u8::try_from(symbol).unwrap_or(0));
        held <<= bits;
        held_bits -= bits;
    }
}

fn length_of(window: u32) -> u32 {
    let wide = u64::from(window);
    let mut bits = BITS_MIN;
    // Bound: at most BITS_MAX - BITS_MIN turns; the last length's limit passes every window.
    while bits < BITS_MAX
        && CANONICAL
            .limit
            .get(bits as usize)
            .is_some_and(|limit| wide >= *limit)
    {
        bits += 1;
    }
    bits
}

fn symbol_of(window: u32, bits: u32) -> u16 {
    let at = bits as usize;
    let code = window >> (WINDOW_BITS - bits);
    let first = CANONICAL.first.get(at).copied().unwrap_or(0);
    let offset = CANONICAL.offset.get(at).copied().unwrap_or(0);
    assert!(code >= first, "a window falls in its length's codes");
    let index = usize::from(offset) + (code - first) as usize;
    CANONICAL.symbols.get(index).copied().unwrap_or(EOS)
}

pub(crate) fn encoded_len(input: &[u8]) -> usize {
    let bits: usize = input
        .iter()
        .map(|byte| usize::from(BITS.get(usize::from(*byte)).copied().unwrap_or(0)))
        .sum();
    bits.div_ceil(8)
}

pub(crate) fn encode(input: &[u8], out: &mut Vec<u8>) {
    let mut held: u64 = 0;
    let mut held_bits: u32 = 0;
    for byte in input {
        let at = usize::from(*byte);
        let code = CODES.get(at).copied().unwrap_or(0);
        let bits = u32::from(BITS.get(at).copied().unwrap_or(0));
        held = (held << bits) | u64::from(code);
        held_bits += bits;
        // Bound: each turn writes 8 of at most 37 held bits.
        while held_bits >= 8 {
            held_bits -= 8;
            out.push(u8::try_from((held >> held_bits) & 0xff).unwrap_or(0));
        }
        held &= (1 << held_bits) - 1;
    }
    if held_bits > 0 {
        let pad = 8 - held_bits;
        out.push(u8::try_from(((held << pad) | ((1 << pad) - 1)) & 0xff).unwrap_or(0));
    }
}
