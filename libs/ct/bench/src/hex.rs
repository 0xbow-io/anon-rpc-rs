use std::hint::black_box;

use ct_hex::{Alphabet, Case};

const MAX_LEN: usize = 1 << 16;

mod incumbent {
    #[derive(Debug)]
    pub(crate) enum DecodeError {
        InvalidHexCharacter,
        OddLength,
        InvalidStringLength,
    }

    pub(crate) fn decode_to_slice(data: &[u8], out: &mut [u8]) -> Result<(), DecodeError> {
        if !data.len().is_multiple_of(2) {
            return Err(DecodeError::OddLength);
        }
        if data.len() / 2 != out.len() {
            return Err(DecodeError::InvalidStringLength);
        }
        let mut invalid = 0;
        let (pairs, _) = data.as_chunks::<2>();
        for (&[high, low], slot) in pairs.iter().zip(out.iter_mut()) {
            let (high, low) = (nibble(high), nibble(low));
            invalid |= high | low;
            let [byte, _] = ((high << 4) | low).to_le_bytes();
            *slot = byte;
        }
        if invalid < 0x10 {
            return Ok(());
        }
        out.fill(0);
        let index = data.iter().position(|digit| nibble(*digit) >= 0x10);
        std::hint::black_box(index);
        Err(DecodeError::InvalidHexCharacter)
    }

    fn nibble(digit: u8) -> u16 {
        let digit = i16::from(digit);
        let decimal = (((0x2f - digit) & (digit - 0x3a)) >> 8) & (digit - 0x2f);
        let upper = (((0x40 - digit) & (digit - 0x47)) >> 8) & (digit - 0x36);
        let lower = (((0x60 - digit) & (digit - 0x67)) >> 8) & (digit - 0x56);
        (-1 + decimal + upper + lower).cast_unsigned()
    }

    pub(crate) fn encode_into(data: &[u8], out: &mut [u8]) {
        for (byte, pair) in data.iter().zip(out.as_chunks_mut::<2>().0) {
            *pair = [lower_digit(byte >> 4), lower_digit(byte & 0x0f)];
        }
    }

    fn lower_digit(value: u8) -> u8 {
        let value = i16::from(value & 0x0f);
        let gap = ((9 - value) >> 8) & 0x27;
        let [digit, _] = (0x30 + value + gap).cast_unsigned().to_le_bytes();
        digit
    }
}

#[inline(never)]
fn case_ours_hex_decode(digits: &[u8], out: &mut [u8]) -> bool {
    ct_hex::decode_to_slice(digits, out, Alphabet::Either).is_ok()
}

#[inline(never)]
fn case_incumbent_hex_decode(digits: &[u8], out: &mut [u8]) -> bool {
    incumbent::decode_to_slice(digits, out).is_ok()
}

#[inline(never)]
fn case_ours_hex_ct_decode(digits: &[u8], out: &mut [u8]) -> bool {
    ct_hex::ct_decode_to_slice(digits, out, Alphabet::Either).is_ok_and(ct_hex::Choice::to_bool)
}

#[inline(never)]
fn case_incumbent_hex_ct_decode(digits: &[u8], out: &mut [u8]) -> bool {
    incumbent::decode_to_slice(digits, out).is_ok()
}

#[inline(never)]
fn case_ours_hex_encode(bytes: &[u8], out: &mut [u8]) -> bool {
    ct_hex::encode_to_str(bytes, out, Case::Lower).is_ok()
}

#[inline(never)]
fn case_incumbent_hex_encode(bytes: &[u8], out: &mut [u8]) -> bool {
    incumbent::encode_into(bytes, out);
    true
}

#[inline(never)]
fn case_ours_hex_ct_encode(bytes: &[u8], out: &mut [u8]) -> bool {
    ct_hex::ct_encode_to_slice(bytes, out, Case::Lower).is_ok()
}

#[inline(never)]
fn case_incumbent_hex_ct_encode(bytes: &[u8], out: &mut [u8]) -> bool {
    incumbent::encode_into(bytes, out);
    true
}

#[inline(never)]
fn case_ours_hex_decode_vec(digits: &[u8], _: &mut [u8]) -> bool {
    black_box(ct_hex::decode(digits, Alphabet::Either)).is_ok()
}

#[inline(never)]
fn case_incumbent_hex_decode_vec(digits: &[u8], _: &mut [u8]) -> bool {
    let mut out = vec![0u8; digits.len() / 2];
    let ok = incumbent::decode_to_slice(digits, &mut out).is_ok();
    black_box(out);
    ok
}

#[inline(never)]
fn case_ours_hex_encode_string(bytes: &[u8], _: &mut [u8]) -> bool {
    !black_box(ct_hex::encode(bytes, Case::Lower)).is_empty()
}

#[inline(never)]
fn case_incumbent_hex_encode_string(bytes: &[u8], _: &mut [u8]) -> bool {
    let mut out = vec![0u8; 2 * bytes.len()];
    incumbent::encode_into(bytes, &mut out);
    !black_box(out).is_empty()
}

type Case2 = fn(&[u8], &mut [u8]) -> bool;

pub(crate) fn run(ours: bool, op: &str, iterations: u64) -> Option<()> {
    let (kind, len) = op.strip_prefix("hex-")?.rsplit_once('-')?;
    let len: usize = len.parse().ok().filter(|&len| len <= MAX_LEN)?;
    let (f, decode): (Case2, bool) = match (kind, ours) {
        ("decode", true) => (case_ours_hex_decode, true),
        ("decode", false) => (case_incumbent_hex_decode, true),
        ("ct-decode", true) => (case_ours_hex_ct_decode, true),
        ("ct-decode", false) => (case_incumbent_hex_ct_decode, true),
        ("encode", true) => (case_ours_hex_encode, false),
        ("encode", false) => (case_incumbent_hex_encode, false),
        ("ct-encode", true) => (case_ours_hex_ct_encode, false),
        ("ct-encode", false) => (case_incumbent_hex_ct_encode, false),
        ("decode-vec", true) => (case_ours_hex_decode_vec, true),
        ("decode-vec", false) => (case_incumbent_hex_decode_vec, true),
        ("encode-string", true) => (case_ours_hex_encode_string, false),
        ("encode-string", false) => (case_incumbent_hex_encode_string, false),
        _ => return None,
    };
    let bytes: Vec<u8> = (0..len)
        .map(|i| u8::try_from(crate::word(i, 7) >> 56).expect("the top octet"))
        .collect();
    let digits: Vec<u8> = ct_hex::encode(&bytes, Case::Lower)
        .bytes()
        .enumerate()
        .map(|(i, digit)| {
            if i % 3 == 0 {
                digit.to_ascii_uppercase()
            } else {
                digit
            }
        })
        .collect();
    let (input, mut out) = if decode {
        (digits, vec![0u8; len])
    } else {
        (bytes, vec![0u8; 2 * len])
    };
    for _ in 0..iterations {
        black_box(f(black_box(&input), black_box(&mut out)));
    }
    black_box(&out);
    Some(())
}
