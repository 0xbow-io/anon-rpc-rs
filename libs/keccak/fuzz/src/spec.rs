use tiny_keccak::{Hasher as _, Xof as _};

pub(crate) const KMAC128_RATE: usize = 168;
pub(crate) const KMAC256_RATE: usize = 136;

fn be_trimmed(x: u64) -> Vec<u8> {
    let bytes = x.to_be_bytes();
    let first = bytes
        .iter()
        .position(|&b| b != 0)
        .unwrap_or(bytes.len() - 1);
    bytes[first..].to_vec()
}

fn left_encode(x: u64) -> Vec<u8> {
    let digits = be_trimmed(x);
    let mut out = vec![u8::try_from(digits.len()).expect("at most 8 bytes")];
    out.extend(digits);
    out
}

fn right_encode(x: u64) -> Vec<u8> {
    let mut out = be_trimmed(x);
    out.push(u8::try_from(out.len()).expect("at most 8 bytes"));
    out
}

fn bits(len: usize) -> u64 {
    8 * u64::try_from(len).expect("lengths fit u64")
}

fn bytepad_prefix(rate: usize, key: &[u8]) -> Vec<u8> {
    let mut z = left_encode(u64::try_from(rate).expect("a rate fits u64"));
    z.extend(left_encode(bits(key.len())));
    z.extend(key);
    z
}

pub(crate) fn tiny_keccak_pads_twice(rate: usize, key_len: usize) -> bool {
    bytepad_prefix(rate, &vec![0; key_len])
        .len()
        .is_multiple_of(rate)
}

pub(crate) fn kmac(
    rate: usize,
    key: &[u8],
    message: &[u8],
    custom: &[u8],
    xof: bool,
    out: &mut [u8],
) {
    let mut x = bytepad_prefix(rate, key);
    while !x.len().is_multiple_of(rate) {
        x.push(0);
    }
    x.extend(message);
    x.extend(right_encode(if xof { 0 } else { bits(out.len()) }));
    let mut cshake = match rate {
        KMAC128_RATE => tiny_keccak::CShake::v128(b"KMAC", custom),
        KMAC256_RATE => tiny_keccak::CShake::v256(b"KMAC", custom),
        _ => panic!("rate {rate} is neither KMAC's"),
    };
    cshake.update(&x);
    cshake.squeeze(out);
}
