use super::{Writer, escape_of, short_escape};
use crate::scan;

#[kani::proof]
#[kani::unwind(9)]
fn every_escape_reads_back_as_its_byte() {
    let byte: u8 = kani::any();
    let escape = escape_of(byte);
    assert_eq!(escape != 0, byte < 0x20 || byte == b'"' || byte == b'\\');
    if escape == 0 {
        return;
    }
    let mut writer = Writer::reusing(String::with_capacity(6));
    writer.escape(byte, escape);
    let text = writer.as_str().as_bytes();
    assert_eq!(text[0], b'\\');
    assert_eq!(scan::escape(text, 1), Ok((u32::from(byte), text.len())));
    kani::cover!(text.len() == 2);
    kani::cover!(text.len() == 6);
}

#[kani::proof]
fn wasm32_escapes_match_the_host() {
    let byte: u8 = kani::any();
    let escape = escape_of(byte);
    kani::assume(escape != 0 && escape != b'u');
    assert_eq!(short_escape(escape).as_bytes(), [b'\\', escape]);
    kani::cover!(escape == b'"');
    kani::cover!(escape == b'f');
}
