use core::hint::black_box;

use ct_hex::{Alphabet, Case, Choice};

#[inline(never)]
fn probe_ct_decode_32(digits: &[u8; 64], out: &mut [u8; 32]) -> Choice {
    ct_hex::ct_decode_to_slice(digits, out, Alphabet::Either).unwrap_or(Choice::FALSE)
}

#[inline(never)]
fn probe_ct_decode_lower_32(digits: &[u8; 64], out: &mut [u8; 32]) -> Choice {
    ct_hex::ct_decode_to_slice(digits, out, Alphabet::Lower).unwrap_or(Choice::FALSE)
}

#[inline(never)]
fn probe_ct_decode_slice(digits: &[u8], out: &mut [u8]) -> Choice {
    ct_hex::ct_decode_to_slice(digits, out, Alphabet::Either).unwrap_or(Choice::FALSE)
}

#[inline(never)]
fn probe_ct_encode_32(bytes: &[u8; 32], out: &mut [u8; 64]) {
    let _ = ct_hex::ct_encode_to_slice(bytes, out, Case::Lower);
}

#[inline(never)]
fn probe_ct_encode_upper_32(bytes: &[u8; 32], out: &mut [u8; 64]) {
    let _ = ct_hex::ct_encode_to_slice(bytes, out, Case::Upper);
}

#[inline(never)]
fn probe_ct_encode_slice(bytes: &[u8], out: &mut [u8]) {
    let _ = ct_hex::ct_encode_to_slice(bytes, out, Case::Lower);
}

#[inline(never)]
fn probe_decode_32(digits: &[u8; 64], out: &mut [u8; 32]) -> bool {
    ct_hex::decode_to_slice(digits, out, Alphabet::Either).is_ok()
}

#[inline(never)]
fn probe_encode_32(bytes: &[u8; 32], out: &mut [u8; 64]) {
    let _ = ct_hex::encode_to_str(bytes, out, Case::Lower);
}

fn main() {
    let digits = black_box([b'a'; 64]);
    let bytes = black_box([0x5a; 32]);
    let mut out = [0u8; 32];
    let mut text = [0u8; 64];
    let mut sink = 0u64;
    sink ^= black_box(probe_ct_decode_32)(&digits, &mut out).mask();
    sink ^= black_box(probe_ct_decode_lower_32)(&digits, &mut out).mask();
    let (slice, slice_out) = black_box((&digits[..62], &mut out[..31]));
    sink ^= black_box(probe_ct_decode_slice)(slice, slice_out).mask();
    black_box(probe_ct_encode_32)(&bytes, &mut text);
    black_box(probe_ct_encode_upper_32)(&bytes, &mut text);
    let (slice, slice_text) = black_box((&bytes[..31], &mut text[..62]));
    black_box(probe_ct_encode_slice)(slice, slice_text);
    sink ^= u64::from(black_box(probe_decode_32)(&digits, &mut out));
    black_box(probe_encode_32)(&bytes, &mut text);
    black_box((sink, out, text));
}
