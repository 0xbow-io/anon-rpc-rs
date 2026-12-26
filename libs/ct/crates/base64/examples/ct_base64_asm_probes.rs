use core::hint::black_box;

use ct_base64::{Alphabet, Base64, Base64UrlUnpadded, Encoding as _};

#[inline(never)]
fn probe_encode_32(bytes: &[u8; 32], text: &mut [u8; 44]) {
    Base64::encode_into(bytes, text);
}

#[inline(never)]
fn probe_encode_url_32(bytes: &[u8; 32], text: &mut [u8; 43]) {
    Base64UrlUnpadded::encode_into(bytes, text);
}

#[inline(never)]
fn probe_encode_slice(bytes: &[u8], text: &mut [u8]) -> bool {
    ct_base64::encode_to_slice(bytes, text, Alphabet::Standard).is_ok()
}

#[inline(never)]
fn probe_decode_44(text: &[u8; 44]) -> Option<Vec<u8>> {
    ct_base64::decode(text, Alphabet::Standard).ok()
}

#[inline(never)]
fn probe_decode_url_43(text: &[u8; 43]) -> Option<Vec<u8>> {
    ct_base64::decode(text, Alphabet::UrlUnpadded).ok()
}

#[inline(never)]
fn probe_decode_slice(text: &[u8]) -> Option<Vec<u8>> {
    ct_base64::decode(text, Alphabet::Standard).ok()
}

fn main() {
    let bytes = black_box([0x5a; 32]);
    let mut text = [0u8; 44];
    let mut url = [0u8; 43];
    black_box(probe_encode_32)(&bytes, &mut text);
    black_box(probe_encode_url_32)(&bytes, &mut url);
    let (slice, slice_text) = black_box((&bytes[..31], &mut text[..44]));
    let encoded = black_box(probe_encode_slice)(slice, slice_text);
    let decoded = black_box(probe_decode_44)(&text);
    let decoded_url = black_box(probe_decode_url_43)(&url);
    let decoded_slice = black_box(probe_decode_slice)(black_box(&text[..40]));
    black_box((encoded, decoded, decoded_url, decoded_slice, text, url));
}
