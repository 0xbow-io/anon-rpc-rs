use ct_hex::{Alphabet, Case, Error};

use crate::harness::{Counts, HEX_DECODE, HEX_ENCODE, HEX_PADDED, agree};
use crate::input::Input;

const DIGITS: &[u8; 22] = b"0123456789abcdefABCDEF";

pub fn run(input: &Input, counts: &mut Counts) {
    let strings = digit_strings(input);
    counts.evaluated(HEX_DECODE);
    counts.evaluated(HEX_PADDED);
    for digits in &strings {
        decode(digits, counts);
        padded(digits, counts);
    }
    counts.evaluated(HEX_ENCODE);
    encode(&input.first, counts);
    encode(&input.second, counts);
}

pub fn digit_strings(input: &Input) -> [Vec<u8>; 3] {
    let mapped = input
        .first
        .iter()
        .map(|&b| DIGITS[usize::from(b) % DIGITS.len()])
        .collect::<Vec<_>>();
    let mut broken = mapped.clone();
    if !broken.is_empty() {
        let at = input.bit as usize % broken.len();
        broken[at] = input.second.first().copied().unwrap_or(b'g');
    }
    [input.first.clone(), mapped, broken]
}

#[cfg(feature = "oracle")]
fn lower_reference(digits: &[u8]) -> Result<Vec<u8>, Error> {
    if let Some(index) = digits
        .iter()
        .position(|b| !(b.is_ascii_digit() || (b'a'..=b'f').contains(b)))
    {
        if digits.len() % 2 == 1 {
            return Err(Error::OddLength);
        }
        return Err(Error::InvalidDigit { index });
    }
    hex_reference(digits)
}

#[cfg(feature = "oracle")]
fn hex_reference(digits: &[u8]) -> Result<Vec<u8>, Error> {
    hex::decode(digits).map_err(|error| match error {
        hex::FromHexError::InvalidHexCharacter { index, .. } => Error::InvalidDigit { index },
        hex::FromHexError::OddLength => Error::OddLength,
        hex::FromHexError::InvalidStringLength => Error::Length,
    })
}

pub fn verdict(result: &Result<Vec<u8>, Error>) -> Vec<u8> {
    match result {
        Ok(bytes) => [&[0u8][..], bytes].concat(),
        Err(Error::InvalidDigit { index }) => [&[1u8][..], &(*index as u64).to_le_bytes()].concat(),
        Err(Error::OddLength) => vec![2],
        Err(Error::Length) => vec![3],
    }
}

fn decode(digits: &[u8], counts: &mut Counts) {
    for (alphabet, oracle, reference) in [
        (
            Alphabet::Either,
            "hex",
            oracle_or!(
                hex_reference(digits),
                ct_hex::decode(digits, Alphabet::Either)
            ),
        ),
        (
            Alphabet::Lower,
            "is_ascii_digit",
            oracle_or!(
                lower_reference(digits),
                ct_hex::decode(digits, Alphabet::Lower)
            ),
        ),
    ] {
        let mine = ct_hex::decode(digits, alphabet);
        agree(
            counts,
            HEX_DECODE,
            oracle,
            &verdict(&mine),
            &verdict(&reference),
        );
        if digits.len() % 2 == 1 {
            continue;
        }
        let mut out = vec![0x5a; digits.len() / 2];
        let valid = ct_hex::ct_decode_to_slice(digits, &mut out, alphabet)
            .expect("an even count of digits")
            .to_bool();
        let ct = if valid { Ok(out) } else { Err(()) };
        let expected = reference.clone().map_err(|_| ());
        let zeroed = ct.is_ok() || out_is_zero(digits, alphabet);
        agree(
            counts,
            HEX_DECODE,
            oracle,
            &[u8::from(ct == expected), u8::from(zeroed)],
            &[1, 1],
        );
        agree(
            counts,
            HEX_DECODE,
            oracle,
            &[u8::from(ct_hex::is_hex(digits, alphabet))],
            &[u8::from(reference.is_ok())],
        );
    }
}

fn out_is_zero(digits: &[u8], alphabet: Alphabet) -> bool {
    let mut out = vec![0x5a; digits.len() / 2];
    let _ = ct_hex::ct_decode_to_slice(digits, &mut out, alphabet);
    out.iter().all(|&b| b == 0)
}

fn padded(digits: &[u8], counts: &mut Counts) {
    let mut out = vec![0x5a; digits.len().div_ceil(2)];
    let mine = ct_hex::decode_padded_to_slice(digits, &mut out, Alphabet::Either).map(|()| out);
    let reference = oracle_or!(
        {
            let lead = usize::from(digits.len() % 2 == 1);
            let mut padded_digits = vec![b'0'; lead];
            padded_digits.extend_from_slice(digits);
            hex_reference(&padded_digits).map_err(|error| match error {
                Error::InvalidDigit { index } => Error::InvalidDigit {
                    index: index - lead,
                },
                other => other,
            })
        },
        mine.clone()
    );
    agree(
        counts,
        HEX_PADDED,
        "hex",
        &verdict(&mine),
        &verdict(&reference),
    );
}

fn encode(bytes: &[u8], counts: &mut Counts) {
    for (case, reference) in [
        (
            Case::Lower,
            oracle_or!(hex::encode(bytes), ct_hex::encode(bytes, Case::Lower)),
        ),
        (
            Case::Upper,
            oracle_or!(hex::encode_upper(bytes), ct_hex::encode(bytes, Case::Upper)),
        ),
    ] {
        agree(
            counts,
            HEX_ENCODE,
            "hex",
            ct_hex::encode(bytes, case).as_bytes(),
            reference.as_bytes(),
        );
        let mut out = vec![0u8; 2 * bytes.len()];
        let text = ct_hex::ct_encode_to_str(bytes, &mut out, case).expect("two digits per byte");
        agree(
            counts,
            HEX_ENCODE,
            "hex",
            text.as_bytes(),
            reference.as_bytes(),
        );
    }
}
