use crate::{Case, ct_encode_to_str, encode_to_str};

const BYTES_MAX: usize = 4;

fn is_digit(octet: u8, case: Case) -> bool {
    match case {
        Case::Lower => octet.is_ascii_digit() || (b'a'..=b'f').contains(&octet),
        Case::Upper => octet.is_ascii_digit() || (b'A'..=b'F').contains(&octet),
    }
}

fn check_text(text: &str, bytes: &[u8], case: Case) {
    assert!(text.len() == 2 * bytes.len());
    for (at, octet) in text.bytes().enumerate() {
        assert!(is_digit(octet, case));
        let value = if octet.is_ascii_digit() {
            octet - b'0'
        } else {
            (octet | 0x20) - b'a' + 10
        };
        let byte = bytes[at / 2];
        let nibble = if at % 2 == 0 { byte >> 4 } else { byte & 0x0f };
        assert!(value == nibble);
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn encoded_text_holds_only_the_alphabet_s_digits() {
    let (bytes, len): ([u8; BYTES_MAX], usize) = (kani::any(), kani::any());
    kani::assume(len <= BYTES_MAX);
    let case = if kani::any() {
        Case::Upper
    } else {
        Case::Lower
    };
    let bytes = &bytes[..len];
    let mut out = [0u8; 2 * BYTES_MAX];
    let text = encode_to_str(bytes, &mut out[..2 * len], case);
    assert!(text.is_ok());
    if let Ok(text) = text {
        check_text(text, bytes, case);
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn ct_encoded_text_holds_only_the_alphabet_s_digits() {
    let (bytes, len): ([u8; BYTES_MAX], usize) = (kani::any(), kani::any());
    kani::assume(len <= BYTES_MAX);
    let case = if kani::any() {
        Case::Upper
    } else {
        Case::Lower
    };
    let bytes = &bytes[..len];
    let mut out = [0u8; 2 * BYTES_MAX];
    let text = ct_encode_to_str(bytes, &mut out[..2 * len], case);
    assert!(text.is_ok());
    if let Ok(text) = text {
        check_text(text, bytes, case);
    }
}
