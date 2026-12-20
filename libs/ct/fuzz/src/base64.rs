#[cfg(feature = "oracle")]
use base64ct::Encoding as _;
use ct_base64::{Alphabet, Base64, Base64Unpadded, Base64UrlUnpadded, Encoding as _, Error};

use crate::harness::{
    B64_DECODE, B64_ENCODE, B64_PADDING_OPTIONAL, B64_VARTIME, Counts, agree, equal,
};
use crate::input::Input;

const STANDARD: &[u8; 65] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/=";
const URL: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

pub fn run(input: &Input, counts: &mut Counts) {
    counts.evaluated(B64_ENCODE);
    for bytes in [&input.first, &input.second] {
        encode(bytes, counts);
    }
    counts.evaluated(B64_DECODE);
    counts.evaluated(B64_VARTIME);
    for text in texts(input, STANDARD, Base64::encode_string(&input.first)) {
        let reference = oracle_or!(
            base64ct::Base64::decode_vec(text_str(&text)).map_err(reference_error),
            Base64::decode_vec(text_str(&text))
        );
        decode(
            &text,
            &Base64::decode_vec(text_str(&text)),
            &reference,
            Base64::encode_string,
            counts,
        );
        vartime(&text, Alphabet::Standard);
    }
    for text in texts(input, URL, Base64UrlUnpadded::encode_string(&input.first)) {
        let reference = oracle_or!(
            base64ct::Base64UrlUnpadded::decode_vec(text_str(&text)).map_err(reference_error),
            Base64UrlUnpadded::decode_vec(text_str(&text))
        );
        decode(
            &text,
            &Base64UrlUnpadded::decode_vec(text_str(&text)),
            &reference,
            Base64UrlUnpadded::encode_string,
            counts,
        );
        vartime(&text, Alphabet::UrlUnpadded);
    }
    for text in texts(input, STANDARD, Base64Unpadded::encode_string(&input.first)) {
        let reference = oracle_or!(
            base64ct::Base64Unpadded::decode_vec(text_str(&text)).map_err(reference_error),
            Base64Unpadded::decode_vec(text_str(&text))
        );
        decode(
            &text,
            &Base64Unpadded::decode_vec(text_str(&text)),
            &reference,
            Base64Unpadded::encode_string,
            counts,
        );
        vartime(&text, Alphabet::StandardUnpadded);
    }
    counts.evaluated(B64_PADDING_OPTIONAL);
    let padded = texts(input, STANDARD, Base64::encode_string(&input.first));
    let unpadded = texts(input, STANDARD, Base64Unpadded::encode_string(&input.first));
    for text in padded.iter().chain(&unpadded) {
        padding_optional(text, counts);
    }
}

#[cfg(feature = "oracle")]
fn tor_reference(text: &str) -> Result<Vec<u8>, Error> {
    if text.len().is_multiple_of(4) {
        base64ct::Base64::decode_vec(text).map_err(reference_error)
    } else {
        base64ct::Base64Unpadded::decode_vec(text).map_err(reference_error)
    }
}

fn padding_optional(text: &[u8], counts: &mut Counts) {
    let mine = ct_base64::decode_padding_optional(text);
    let reference = oracle_or!(
        tor_reference(text_str(text)),
        ct_base64::decode_padding_optional(text)
    );
    agree(
        counts,
        B64_PADDING_OPTIONAL,
        "base64ct as tor-netdoc's B64 picks it",
        &verdict(&mine),
        &verdict(&reference),
    );
    if let Ok(bytes) = &mine {
        let reencoded = [
            Base64::encode_string(bytes),
            Base64Unpadded::encode_string(bytes),
        ];
        agree(
            counts,
            B64_PADDING_OPTIONAL,
            "the text decoded",
            &[u8::from(reencoded.iter().any(|t| t.as_bytes() == text))],
            &[1],
        );
    }
}

pub fn texts(input: &Input, alphabet: &[u8], encoded: String) -> [Vec<u8>; 4] {
    let raw = input
        .first
        .iter()
        .map(|&b| if b.is_ascii() { b } else { b'?' })
        .collect::<Vec<_>>();
    let mapped = input
        .first
        .iter()
        .map(|&b| alphabet[usize::from(b) % alphabet.len()])
        .collect::<Vec<_>>();
    let encoded = encoded.into_bytes();
    let mut broken = encoded.clone();
    if !broken.is_empty() {
        let at = input.bit as usize % broken.len();
        let symbol = input.second.first().copied().unwrap_or(b'B');
        broken[at] = if symbol.is_ascii() { symbol } else { b'?' };
    }
    [raw, mapped, encoded, broken]
}

pub fn text_str(text: &[u8]) -> &str {
    std::str::from_utf8(text).expect("every text is ASCII")
}

#[cfg(feature = "oracle")]
fn reference_error(error: base64ct::Error) -> Error {
    match error {
        base64ct::Error::InvalidEncoding => Error::InvalidEncoding,
        base64ct::Error::InvalidLength => Error::InvalidLength,
    }
}

pub fn verdict(result: &Result<Vec<u8>, Error>) -> Vec<u8> {
    match result {
        Ok(bytes) => [&[0u8][..], bytes].concat(),
        Err(Error::InvalidEncoding) => vec![1],
        Err(Error::InvalidLength) => vec![2],
    }
}

fn vartime(text: &[u8], alphabet: Alphabet) {
    equal(
        B64_VARTIME,
        "the constant-time decode",
        &verdict(&ct_base64::vartime_decode_in_place(text.to_vec(), alphabet)),
        &verdict(&ct_base64::decode(text, alphabet)),
    );
}

fn decode(
    text: &[u8],
    mine: &Result<Vec<u8>, Error>,
    reference: &Result<Vec<u8>, Error>,
    reencode: fn(&[u8]) -> String,
    counts: &mut Counts,
) {
    agree(
        counts,
        B64_DECODE,
        "base64ct",
        &verdict(mine),
        &verdict(reference),
    );
    if let Ok(bytes) = mine {
        agree(
            counts,
            B64_DECODE,
            "the text decoded",
            reencode(bytes).as_bytes(),
            text,
        );
    }
}

fn encode(bytes: &[u8], counts: &mut Counts) {
    for (mine, reference, len) in [
        (
            Base64::encode_string(bytes),
            oracle_or!(
                base64ct::Base64::encode_string(bytes),
                Base64::encode_string(bytes)
            ),
            Base64::encoded_len(bytes.len()),
        ),
        (
            Base64UrlUnpadded::encode_string(bytes),
            oracle_or!(
                base64ct::Base64UrlUnpadded::encode_string(bytes),
                Base64UrlUnpadded::encode_string(bytes)
            ),
            Base64UrlUnpadded::encoded_len(bytes.len()),
        ),
        (
            Base64Unpadded::encode_string(bytes),
            oracle_or!(
                base64ct::Base64Unpadded::encode_string(bytes),
                Base64Unpadded::encode_string(bytes)
            ),
            Base64Unpadded::encoded_len(bytes.len()),
        ),
    ] {
        agree(
            counts,
            B64_ENCODE,
            "base64ct",
            mine.as_bytes(),
            reference.as_bytes(),
        );
        agree(
            counts,
            B64_ENCODE,
            "base64ct",
            &(len as u64).to_le_bytes(),
            &(reference.len() as u64).to_le_bytes(),
        );
    }
    let mut out = vec![0u8; Base64::encoded_len(bytes.len())];
    Base64::encode_into(bytes, &mut out);
    agree(
        counts,
        B64_ENCODE,
        "base64ct",
        &out,
        oracle_or!(
            base64ct::Base64::encode_string(bytes),
            Base64::encode_string(bytes)
        )
        .as_bytes(),
    );
    let mut short = vec![0u8; Base64::encoded_len(bytes.len()) + 1];
    let refused = ct_base64::encode_to_slice(bytes, &mut short, Alphabet::Standard);
    agree(
        counts,
        B64_ENCODE,
        "a buffer of the wrong length",
        &[u8::from(refused == Err(Error::InvalidLength))],
        &[1],
    );
}
