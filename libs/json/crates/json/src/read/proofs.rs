use super::{Parser, eight_digits, word_hit};
use crate::de::KeyField;
use crate::error::{Error, Syntax};
use crate::stack::RECURSION_LIMIT;

#[kani::proof]
#[kani::unwind(30)]
fn entering_refuses_exactly_at_the_limit() {
    let remaining: u16 = kani::any();
    kani::assume(remaining >= 1 && remaining <= RECURSION_LIMIT);
    let mut parser = Parser::new("[");
    parser.remaining_depth = remaining;
    let open = parser.open_depth();
    match parser.enter() {
        Ok(()) => {
            assert!(remaining >= 2);
            assert_eq!(parser.open_depth(), open + 1);
            assert!(parser.open_depth() < RECURSION_LIMIT);
            parser.leave();
            assert_eq!(parser.open_depth(), open);
        }
        Err(error) => {
            assert_eq!(remaining, 1);
            assert_eq!(error, Error::syntax(Syntax::RecursionLimitExceeded, 1));
            assert_eq!(parser.open_depth(), RECURSION_LIMIT);
        }
    }
}

#[kani::proof]
#[kani::unwind(9)]
fn the_value_of_every_eight_digits() {
    let word: [u8; 8] = kani::any();
    let mut value = Some(0_u64);
    for byte in word {
        value = match (value, byte) {
            (Some(value), b'0'..=b'9') => Some(value * 10 + u64::from(byte - b'0')),
            _ => None,
        };
    }
    assert_eq!(eight_digits(u64::from_le_bytes(word)), value);
    kani::cover!(value.is_none());
    kani::cover!(value == Some(99_999_999));
}

fn word_hit_model(src: &[u8], start: usize, field: &KeyField) -> bool {
    let quoted = usize::from(field.len);
    let [first, last] = field.words;
    let at = |offset: usize| src.get(start + offset).copied();
    if quoted == 0 || quoted > 16 || start >= src.len() {
        return false;
    }
    if quoted <= 8 {
        return (0..8).all(|offset| {
            if offset < quoted {
                at(offset).unwrap_or(0) == first[offset]
            } else {
                first[offset] == 0
            }
        });
    }
    start + quoted <= src.len()
        && (0..8).all(|offset| at(offset) == Some(first[offset]))
        && (0..8).all(|offset| at(quoted - 8 + offset) == Some(last[offset]))
}

#[kani::proof]
#[kani::unwind(19)]
fn the_word_compare_is_its_byte_model() {
    let bytes: [u8; 18] = kani::any();
    let length: usize = kani::any();
    kani::assume(length <= bytes.len());
    let src = &bytes[..length];
    let start: usize = kani::any();
    kani::assume(start <= 18);
    let field = KeyField {
        words: kani::any(),
        len: kani::any(),
        sorted_next: 0,
        sorted_rank: 0,
    };
    assert_eq!(
        word_hit(src, start, &field),
        word_hit_model(src, start, &field)
    );
    kani::cover!(word_hit(src, start, &field));
}
