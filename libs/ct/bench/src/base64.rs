use std::hint::black_box;

use base64_0_23::Engine as _;
use base64_0_23::engine::general_purpose::STANDARD_NO_PAD;
use base64ct::Encoding as _;
use ct_base64::{Base64, Base64Unpadded, Base64UrlUnpadded, Encoding as _};

const MAX_LEN: usize = 1 << 21;

#[expect(dead_code, reason = "a verbatim copy of the replaced code")]
mod incumbent {
    use std::fmt;

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Error {
        InvalidEncoding,
        InvalidLength,
    }

    impl fmt::Display for Error {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            formatter.write_str(match self {
                Self::InvalidEncoding => "invalid Base64 encoding",
                Self::InvalidLength => "invalid Base64 length",
            })
        }
    }

    pub trait Encoding {
        const SYMBOL_62: u8;
        const SYMBOL_63: u8;
        const PADDED: bool;

        #[must_use]
        fn encode_string(input: &[u8]) -> String {
            let mut text = vec![0; encoded_len(input.len(), Self::PADDED)];
            encode(input, &mut text, alphabet::<Self>());
            let text = String::from_utf8(text);
            assert!(text.is_ok(), "every byte written is an ASCII symbol");
            text.unwrap_or_default()
        }

        #[must_use]
        fn encoded_len(input_len: usize) -> usize {
            encoded_len(input_len, Self::PADDED)
        }

        fn encode_into(input: &[u8], text: &mut [u8]) {
            encode(input, text, alphabet::<Self>());
        }

        fn decode_vec(input: &str) -> Result<Vec<u8>, Error> {
            decode(input.as_bytes(), alphabet::<Self>())
        }
    }

    #[derive(Debug, Clone, Copy)]
    pub struct Base64;

    impl Encoding for Base64 {
        const SYMBOL_62: u8 = b'+';
        const SYMBOL_63: u8 = b'/';
        const PADDED: bool = true;
    }

    #[derive(Debug, Clone, Copy)]
    pub struct Base64UrlUnpadded;

    impl Encoding for Base64UrlUnpadded {
        const SYMBOL_62: u8 = b'-';
        const SYMBOL_63: u8 = b'_';
        const PADDED: bool = false;
    }

    const PAD: u8 = b'=';

    #[derive(Clone, Copy)]
    struct Alphabet {
        extra: [u8; 2],
        padded: bool,
    }

    const fn alphabet<E: Encoding + ?Sized>() -> Alphabet {
        Alphabet {
            extra: [E::SYMBOL_62, E::SYMBOL_63],
            padded: E::PADDED,
        }
    }

    #[inline(never)]
    fn encode(input: &[u8], text: &mut [u8], alphabet: Alphabet) {
        assert_eq!(
            text.len(),
            encoded_len(input.len(), alphabet.padded),
            "text sized for the input"
        );
        let (blocks, rest) = input.as_chunks::<3>();
        let (whole, tail) = text.split_at_mut(blocks.len() * 4);
        encode_whole(blocks, whole.as_chunks_mut::<4>().0, alphabet.extra);
        if !rest.is_empty() {
            let (symbols, len) = encode_last_block(rest, alphabet);
            assert_eq!(tail.len(), len, "the tail holds the last block's symbols");
            tail.iter_mut()
                .zip(symbols)
                .for_each(|(slot, symbol)| *slot = symbol);
        }
    }

    const fn encoded_len(input_len: usize, padded: bool) -> usize {
        let blocks = input_len / 3;
        let rest = input_len - 3 * blocks;
        let last = match (rest, padded) {
            (0, _) => 0,
            (_, true) => 4,
            (_, false) => rest + 1,
        };
        4 * blocks + last
    }

    #[inline(never)]
    fn decode(text: &[u8], alphabet: Alphabet) -> Result<Vec<u8>, Error> {
        let symbols = if alphabet.padded {
            if !text.len().is_multiple_of(4) {
                return Err(Error::InvalidEncoding);
            }
            let last = text.last() == Some(&PAD);
            let second = text.len() >= 2 && text.get(text.len() - 2) == Some(&PAD);
            if second && !last {
                return Err(Error::InvalidEncoding);
            }
            text.get(..text.len() - usize::from(last) - usize::from(second))
                .unwrap_or_default()
        } else {
            text
        };
        let mut bytes = vec![0; decoded_len(symbols.len())];
        let (blocks, rest) = symbols.as_chunks::<4>();
        let (whole, tail) = bytes.split_at_mut(blocks.len() * 3);
        let mut invalid = i16::from(rest.len() == 1);
        invalid |= decode_whole(blocks, whole.as_chunks_mut::<3>().0, alphabet.extra);
        let mut block = [b'A'; 4];
        block
            .iter_mut()
            .zip(rest)
            .for_each(|(slot, symbol)| *slot = *symbol);
        let decoded = decode_block(block, alphabet.extra);
        tail.iter_mut()
            .zip(decoded)
            .for_each(|(slot, byte)| *slot = byte);
        if invalid != 0 || !round_trips(text, &bytes, alphabet) {
            return Err(Error::InvalidEncoding);
        }
        Ok(bytes)
    }

    fn round_trips(text: &[u8], bytes: &[u8], alphabet: Alphabet) -> bool {
        if text.is_empty() {
            return bytes.is_empty();
        }
        let text_block = text
            .get(text.len().saturating_sub(1) / 4 * 4..)
            .unwrap_or_default();
        let bytes_block = bytes
            .get(bytes.len().saturating_sub(1) / 3 * 3..)
            .unwrap_or_default();
        if bytes_block.is_empty() {
            return false;
        }
        let (symbols, len) = encode_last_block(bytes_block, alphabet);
        len == text_block.len()
            && symbols
                .iter()
                .zip(text_block)
                .fold(0, |differ, (ours, theirs)| differ | (ours ^ theirs))
                == 0
    }

    fn encode_last_block(rest: &[u8], alphabet: Alphabet) -> ([u8; 4], usize) {
        assert!(
            (1..=3).contains(&rest.len()),
            "a last block holds one to three bytes"
        );
        let mut block = [0; 3];
        block
            .iter_mut()
            .zip(rest)
            .for_each(|(slot, byte)| *slot = *byte);
        let mut symbols = unpack(block).map(|value| symbol_of(value, alphabet.extra));
        let used = rest.len() + 1;
        if !alphabet.padded {
            return (symbols, used);
        }
        symbols
            .iter_mut()
            .skip(used)
            .for_each(|symbol| *symbol = PAD);
        (symbols, 4)
    }

    const fn decoded_len(symbols: usize) -> usize {
        let blocks = symbols / 4;
        3 * blocks + 3 * (symbols - 4 * blocks) / 4
    }

    const PASS_BLOCKS: usize = 16;

    fn encode_whole(blocks: &[[u8; 3]], text: &mut [[u8; 4]], extra: [u8; 2]) {
        assert_eq!(blocks.len(), text.len(), "a block for every four symbols");
        for (symbols, block) in text.iter_mut().zip(blocks) {
            for (symbol, value) in symbols.iter_mut().zip(unpack(*block)) {
                *symbol = symbol_of(value, extra);
            }
        }
    }

    fn decode_whole(blocks: &[[u8; 4]], bytes: &mut [[u8; 3]], extra: [u8; 2]) -> i16 {
        assert_eq!(blocks.len(), bytes.len(), "three bytes for every block");
        let mut any = 0;
        for (blocks, bytes) in blocks
            .chunks(PASS_BLOCKS)
            .zip(bytes.chunks_mut(PASS_BLOCKS))
        {
            let mut values = [[0; 4]; PASS_BLOCKS];
            for (value, symbol) in values
                .as_flattened_mut()
                .iter_mut()
                .zip(blocks.as_flattened())
            {
                let decoded = value_of(*symbol, extra);
                any |= decoded;
                *value = decoded.cast_unsigned().to_le_bytes()[0];
            }
            for (bytes, values) in bytes.iter_mut().zip(values) {
                *bytes = pack(values);
            }
        }
        (any >> 8) & 1
    }

    const fn unpack([first, second, third]: [u8; 3]) -> [u8; 4] {
        [
            first >> 2,
            ((first << 4) | (second >> 4)) & 0x3f,
            ((second << 2) | (third >> 6)) & 0x3f,
            third & 0x3f,
        ]
    }

    const fn pack([a, b, c, d]: [u8; 4]) -> [u8; 3] {
        [(a << 2) | (b >> 4), (b << 4) | (c >> 2), (c << 6) | d]
    }

    fn decode_block(block: [u8; 4], extra: [u8; 2]) -> [u8; 3] {
        pack(block.map(|symbol| value_of(symbol, extra).cast_unsigned().to_le_bytes()[0]))
    }

    const fn in_range(value: i16, low: i16, high: i16) -> i16 {
        ((low - 1 - value) & (value - (high + 1))) >> 8
    }

    fn value_of(symbol: u8, [s62, s63]: [u8; 2]) -> i16 {
        let symbol = i16::from(symbol);
        let (s62, s63) = (i16::from(s62), i16::from(s63));
        -1 + (in_range(symbol, 0x41, 0x5a) & (symbol - 0x41 + 1))
            + (in_range(symbol, 0x61, 0x7a) & (symbol - 0x61 + 27))
            + (in_range(symbol, 0x30, 0x39) & (symbol - 0x30 + 53))
            + (in_range(symbol, s62, s62) & 63)
            + (in_range(symbol, s63, s63) & 64)
    }

    fn symbol_of(value: u8, [s62, s63]: [u8; 2]) -> u8 {
        let value = value & 0x3f;
        let at_least =
            |bound: u8| ((bound - 1).wrapping_sub(value).cast_signed() >> 7).cast_unsigned();
        0x41_u8
            .wrapping_add(value)
            .wrapping_add(at_least(26) & 6)
            .wrapping_add(at_least(52) & 0x4b_u8.wrapping_neg())
            .wrapping_add(at_least(62) & s62.wrapping_sub(0x3a))
            .wrapping_add(at_least(63) & s63.wrapping_sub(s62).wrapping_sub(1))
    }
}

#[inline(never)]
fn case_ours_b64_encode(bytes: &[u8], out: &mut [u8]) -> usize {
    Base64::encode_into(bytes, out);
    out.len()
}

#[inline(never)]
fn case_incumbent_b64_encode(bytes: &[u8], out: &mut [u8]) -> usize {
    <incumbent::Base64 as incumbent::Encoding>::encode_into(bytes, out);
    out.len()
}

#[inline(never)]
fn case_ours_b64_url_encode(bytes: &[u8], out: &mut [u8]) -> usize {
    Base64UrlUnpadded::encode_into(bytes, out);
    out.len()
}

#[inline(never)]
fn case_incumbent_b64_url_encode(bytes: &[u8], out: &mut [u8]) -> usize {
    <incumbent::Base64UrlUnpadded as incumbent::Encoding>::encode_into(bytes, out);
    out.len()
}

#[inline(never)]
fn case_ours_b64_decode(text: &[u8], _out: &mut [u8]) -> usize {
    Base64::decode_vec(as_str(text)).map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_incumbent_b64_decode(text: &[u8], _out: &mut [u8]) -> usize {
    <incumbent::Base64 as incumbent::Encoding>::decode_vec(as_str(text))
        .map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_ours_b64_url_decode(text: &[u8], _out: &mut [u8]) -> usize {
    Base64UrlUnpadded::decode_vec(as_str(text)).map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_incumbent_b64_url_decode(text: &[u8], _out: &mut [u8]) -> usize {
    <incumbent::Base64UrlUnpadded as incumbent::Encoding>::decode_vec(as_str(text))
        .map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_ours_b64_nopad_encode(bytes: &[u8], out: &mut [u8]) -> usize {
    Base64Unpadded::encode_into(bytes, out);
    out.len()
}

#[inline(never)]
fn case_base64_b64_nopad_encode(bytes: &[u8], out: &mut [u8]) -> usize {
    STANDARD_NO_PAD
        .encode_slice(bytes, out)
        .expect("the buffer holds the text")
}

#[inline(never)]
fn case_base64ct_b64_nopad_encode(bytes: &[u8], out: &mut [u8]) -> usize {
    base64ct::Base64Unpadded::encode(bytes, out)
        .expect("the buffer holds the text")
        .len()
}

#[inline(never)]
fn case_base64ct_b64_nopad_decode(text: &[u8], _out: &mut [u8]) -> usize {
    base64ct::Base64Unpadded::decode_vec(as_str(text)).map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_ours_b64_nopad_decode(text: &[u8], _out: &mut [u8]) -> usize {
    Base64Unpadded::decode_vec(as_str(text)).map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_base64_b64_nopad_decode(text: &[u8], _out: &mut [u8]) -> usize {
    STANDARD_NO_PAD.decode(text).map_or(0, |bytes| bytes.len())
}

fn as_str(text: &[u8]) -> &str {
    std::str::from_utf8(text).expect("Base64 text is ASCII")
}

type Case = fn(&[u8], &mut [u8]) -> usize;

pub(crate) fn run_crate(imp: &str, op: &str, iterations: u64) -> Option<()> {
    let (kind, len) = op.strip_prefix("b64-")?.rsplit_once('-')?;
    let len: usize = len.parse().ok().filter(|&len| len <= MAX_LEN)?;
    let f: Case = match (imp, kind) {
        ("base64-0.23", "nopad-encode") => case_base64_b64_nopad_encode,
        ("base64-0.23", "nopad-decode") => case_base64_b64_nopad_decode,
        ("base64ct", "nopad-encode") => case_base64ct_b64_nopad_encode,
        ("base64ct", "nopad-decode") => case_base64ct_b64_nopad_decode,
        _ => return None,
    };
    let bytes = input(len);
    let text = Base64Unpadded::encode_string(&bytes);
    let (fed, out) = if kind == "nopad-decode" {
        (text.into_bytes(), Vec::new())
    } else {
        (bytes, vec![0u8; text.len()])
    };
    repeat(f, &fed, out, iterations);
    Some(())
}

fn input(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from(crate::word(i, 11) >> 56).expect("the top octet"))
        .collect()
}

fn repeat(f: Case, input: &[u8], mut out: Vec<u8>, iterations: u64) {
    for _ in 0..iterations {
        black_box(f(black_box(input), black_box(&mut out)));
    }
    black_box(&out);
}

pub(crate) fn run(ours: bool, op: &str, iterations: u64) -> Option<()> {
    let (kind, len) = op.strip_prefix("b64-")?.rsplit_once('-')?;
    let len: usize = len.parse().ok().filter(|&len| len <= MAX_LEN)?;
    if kind.starts_with("nopad-") {
        return run_nopad(ours, kind, len, iterations);
    }
    let (f, decode, url): (Case, bool, bool) = match (kind, ours) {
        ("encode", true) => (case_ours_b64_encode, false, false),
        ("encode", false) => (case_incumbent_b64_encode, false, false),
        ("url-encode", true) => (case_ours_b64_url_encode, false, true),
        ("url-encode", false) => (case_incumbent_b64_url_encode, false, true),
        ("decode", true) => (case_ours_b64_decode, true, false),
        ("decode", false) => (case_incumbent_b64_decode, true, false),
        ("url-decode", true) => (case_ours_b64_url_decode, true, true),
        ("url-decode", false) => (case_incumbent_b64_url_decode, true, true),
        _ => return None,
    };
    let bytes = input(len);
    let text = if url {
        Base64UrlUnpadded::encode_string(&bytes)
    } else {
        Base64::encode_string(&bytes)
    };
    let (fed, out) = if decode {
        (text.into_bytes(), Vec::new())
    } else {
        (bytes, vec![0u8; text.len()])
    };
    repeat(f, &fed, out, iterations);
    Some(())
}

fn run_nopad(ours: bool, kind: &str, len: usize, iterations: u64) -> Option<()> {
    let f: Case = match (kind, ours) {
        ("nopad-encode", true) => case_ours_b64_nopad_encode,
        ("nopad-decode", true) => case_ours_b64_nopad_decode,
        _ => return None,
    };
    let bytes = input(len);
    let text = Base64Unpadded::encode_string(&bytes);
    let (fed, out) = if kind == "nopad-decode" {
        (text.into_bytes(), Vec::new())
    } else {
        (bytes, vec![0u8; text.len()])
    };
    repeat(f, &fed, out, iterations);
    Some(())
}
