use super::first_escape;

#[kani::proof]
#[kani::unwind(9)]
fn the_first_escape_of_every_word() {
    let word: [u8; 8] = kani::any();
    let mut first = None;
    for (index, &byte) in word.iter().enumerate() {
        if first.is_none() && (byte < 0x20 || byte == b'"' || byte == b'\\') {
            first = Some(index);
        }
    }
    assert_eq!(first_escape(word), first);
    kani::cover!(first.is_none());
    kani::cover!(first == Some(7));
}

#[kani::proof]
fn the_value_of_every_hex_digit() {
    let byte: u8 = kani::any();
    let value = ct_hex::nibble(byte);
    assert_eq!(value.map(u32::from), char::from(byte).to_digit(16));
    kani::cover!(value.is_none());
    kani::cover!(value == Some(15));
}
