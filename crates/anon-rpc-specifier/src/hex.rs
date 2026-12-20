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

pub fn decode_prefixed(text: &str) -> Option<Vec<u8>> {
    let digits = text.strip_prefix("0x")?;
    ct_hex::decode(digits.as_bytes(), Alphabet::Either).ok()
}

pub fn decode_array<const N: usize>(text: &str) -> Option<[u8; N]> {
    let digits = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .unwrap_or(text);
    ct_hex::decode_array(digits.as_bytes(), Alphabet::Either).ok()
}
