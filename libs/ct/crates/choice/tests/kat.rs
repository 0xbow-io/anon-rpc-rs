#![expect(
    clippy::many_single_char_names,
    reason = "the vector fields' names: a, b, c, e"
)]

use ct_choice::{Choice, CtEq, CtOrd, CtSelect};

const VECTORS: &str = include_str!("../../../vectors/choice.txt");
const VECTOR_COUNT: usize = 2274;

fn hex(text: &str) -> u128 {
    u128::from_str_radix(text, 16).expect("a hex number")
}

fn octets(text: &str) -> Vec<u8> {
    if text == "-" {
        return Vec::new();
    }
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("a hex octet"))
        .collect()
}

fn bit(text: &str) -> bool {
    match text {
        "0" => false,
        "1" => true,
        _ => panic!("{text} is not a bit"),
    }
}

macro_rules! width {
    ($u:ty, $s:ty) => {
        (
            |a: u128, b: u128, e: bool| -> bool {
                let (x, y) = (<$u>::try_from(a).unwrap(), <$u>::try_from(b).unwrap());
                x.ct_eq(&y).to_bool() == e
                    && x.ct_ne(&y).to_bool() != e
                    && x.cast_signed().ct_eq(&y.cast_signed()).to_bool() == e
            },
            |a: u128, b: u128, e: bool| -> bool {
                let (x, y) = (<$u>::try_from(a).unwrap(), <$u>::try_from(b).unwrap());
                x.ct_lt(&y).to_bool() == e
                    && y.ct_gt(&x).to_bool() == e
                    && x.ct_ge(&y).to_bool() != e
                    && y.ct_le(&x).to_bool() != e
            },
            |a: u128, b: u128, c: bool, e: u128| -> bool {
                let (x, y) = (<$u>::try_from(a).unwrap(), <$u>::try_from(b).unwrap());
                let choice = Choice::from_bit(u64::from(c));
                let (mut first, mut second) = (x, y);
                <$u>::ct_swap(&mut first, &mut second, choice);
                let mut assigned = x;
                assigned.ct_assign(&y, choice);
                let signed = <$s>::ct_select(&x.cast_signed(), &y.cast_signed(), choice);
                u128::from(<$u>::ct_select(&x, &y, choice)) == e
                    && u128::from(assigned) == e
                    && u128::from(first) == e
                    && u128::from(second) == if c { a } else { b }
                    && u128::from(signed.cast_unsigned()) == e
            },
        )
    };
}

type Checks = (
    fn(u128, u128, bool) -> bool,
    fn(u128, u128, bool) -> bool,
    fn(u128, u128, bool, u128) -> bool,
);

fn checks(width: &str) -> Checks {
    match width {
        "8" => width!(u8, i8),
        "16" => width!(u16, i16),
        "32" => width!(u32, i32),
        "64" => width!(u64, i64),
        other => panic!("width {other}"),
    }
}

#[test]
fn every_vector_agrees() {
    let mut count = 0;
    for line in VECTORS.lines() {
        let fields: Vec<&str> = line.split(' ').collect();
        let ok = match fields.as_slice() {
            ["eq", "128", a, b, e] => {
                let (x, y) = (hex(a), hex(b));
                x.ct_eq(&y).to_bool() == bit(e)
            }
            ["sel", "128", a, b, c, e] => {
                let (x, y) = (hex(a), hex(b));
                u128::ct_select(&x, &y, Choice::from_bit(u64::from(bit(c)))) == hex(e)
            }
            ["eq", w, a, b, e] => checks(w).0(hex(a), hex(b), bit(e)),
            ["lt", w, a, b, e] => checks(w).1(hex(a), hex(b), bit(e)),
            ["sel", w, a, b, c, e] => checks(w).2(hex(a), hex(b), bit(c), hex(e)),
            ["eqs", "-", a, b, e] => {
                let (x, y) = (octets(a), octets(b));
                x.as_slice().ct_eq(y.as_slice()).to_bool() == bit(e)
            }
            _ => panic!("malformed vector: {line}"),
        };
        assert!(ok, "vector disagrees: {line}");
        count += 1;
    }
    assert_eq!(count, VECTOR_COUNT);
}
