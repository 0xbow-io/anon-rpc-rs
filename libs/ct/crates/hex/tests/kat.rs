use ct_hex::{Alphabet, Case, Error};

const VECTORS: &str = include_str!("../../../vectors/hex.txt");
const VECTOR_COUNT: usize = 716;

fn octets(text: &str) -> Vec<u8> {
    if text == "-" {
        return Vec::new();
    }
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("a hex octet"))
        .collect()
}

fn alphabet(text: &str) -> Alphabet {
    match text {
        "E" => Alphabet::Either,
        "L" => Alphabet::Lower,
        _ => panic!("{text} is not an alphabet"),
    }
}

fn value(text: &str) -> Option<u8> {
    (text != "-").then(|| text.parse().expect("a digit value"))
}

fn expected(text: &str) -> Result<Vec<u8>, Error> {
    match text {
        "odd" => Err(Error::OddLength),
        _ => match text.strip_prefix("bad:") {
            Some(index) => Err(Error::InvalidDigit {
                index: index.parse().expect("an index"),
            }),
            None => Ok(octets(text)),
        },
    }
}

fn check_decode(alphabet: Alphabet, digits: &[u8], want: &Result<Vec<u8>, Error>) {
    let got = ct_hex::decode(digits, alphabet);
    assert_eq!(&got, want, "decode {digits:?}");
    if digits.len() % 2 == 1 {
        let mut out = vec![0u8; digits.len() / 2];
        assert_eq!(
            ct_hex::ct_decode_to_slice(digits, &mut out, alphabet).map(ct_hex::Choice::to_bool),
            Err(Error::OddLength)
        );
        return;
    }
    let mut out = vec![0xa5u8; digits.len() / 2];
    let slice = ct_hex::decode_to_slice(digits, &mut out, alphabet);
    let mut secret = vec![0xa5u8; digits.len() / 2];
    let valid = ct_hex::ct_decode_to_slice(digits, &mut secret, alphabet)
        .expect("an even count of digits")
        .to_bool();
    match want {
        Ok(bytes) => {
            assert_eq!(slice, Ok(()));
            assert_eq!(&out, bytes);
            assert!(valid, "ct decode accepts {digits:?}");
            assert_eq!(&secret, bytes);
            assert!(ct_hex::is_hex(digits, alphabet));
        }
        Err(error) => {
            assert_eq!(slice, Err(*error));
            assert!(out.iter().all(|&b| b == 0), "a refusal leaves no bytes");
            assert!(!valid, "ct decode refuses {digits:?}");
            assert!(
                secret.iter().all(|&b| b == 0),
                "a ct refusal leaves no bytes"
            );
            assert!(!ct_hex::is_hex(digits, alphabet));
        }
    }
    let mut short = vec![0u8; digits.len() / 2 + 1];
    assert_eq!(
        ct_hex::decode_to_slice(digits, &mut short, alphabet),
        Err(Error::Length)
    );
    assert_eq!(
        ct_hex::ct_decode_to_slice(digits, &mut short, alphabet).map(ct_hex::Choice::to_bool),
        Err(Error::Length)
    );
}

fn check_padded(alphabet: Alphabet, digits: &[u8], want: &Result<Vec<u8>, Error>) {
    let mut out = vec![0xa5u8; digits.len().div_ceil(2)];
    let got = ct_hex::decode_padded_to_slice(digits, &mut out, alphabet).map(|()| out.clone());
    assert_eq!(&got, want, "padded decode {digits:?}");
    if got.is_err() {
        assert!(out.iter().all(|&b| b == 0), "a refusal leaves no bytes");
    }
    let mut wrong = vec![0u8; digits.len().div_ceil(2) + 1];
    assert_eq!(
        ct_hex::decode_padded_to_slice(digits, &mut wrong, alphabet),
        Err(Error::Length)
    );
}

fn check_encode(case: Case, bytes: &[u8], want: &str) {
    assert_eq!(ct_hex::encode(bytes, case), want);
    let mut out = vec![0u8; 2 * bytes.len()];
    assert_eq!(ct_hex::encode_to_str(bytes, &mut out, case), Ok(want));
    let mut secret = vec![0u8; 2 * bytes.len()];
    assert_eq!(ct_hex::ct_encode_to_str(bytes, &mut secret, case), Ok(want));
    let mut wrong = vec![0u8; 2 * bytes.len() + 1];
    assert_eq!(
        ct_hex::ct_encode_to_slice(bytes, &mut wrong, case),
        Err(Error::Length)
    );
    assert_eq!(
        ct_hex::encode_to_str(bytes, &mut wrong, case),
        Err(Error::Length)
    );
    let alphabets: &[Alphabet] = match case {
        Case::Lower => &[Alphabet::Either, Alphabet::Lower],
        Case::Upper => &[Alphabet::Either],
    };
    for &alphabet in alphabets {
        assert_eq!(
            ct_hex::decode(want.as_bytes(), alphabet).as_deref(),
            Ok(bytes)
        );
    }
}

#[test]
fn vectors() {
    let mut count = 0;
    for line in VECTORS.lines() {
        let fields = line.split(' ').collect::<Vec<_>>();
        match fields.as_slice() {
            ["nib", byte, either, lower] => {
                let byte = octets(byte)[0];
                assert_eq!(ct_hex::nibble(byte), value(either), "nibble {byte:#04x}");
                assert_eq!(
                    ct_hex::nibble_in(byte, Alphabet::Lower),
                    value(lower),
                    "lowercase nibble {byte:#04x}"
                );
                if let Some(nibble) = value(either) {
                    let case = if byte.is_ascii_uppercase() {
                        Case::Upper
                    } else {
                        Case::Lower
                    };
                    assert_eq!(ct_hex::digit(nibble, case), byte);
                }
            }
            ["dec", a, digits, out] => check_decode(alphabet(a), &octets(digits), &expected(out)),
            ["pad", a, digits, out] => check_padded(alphabet(a), &octets(digits), &expected(out)),
            ["enc", case, bytes, digits] => {
                let case = match *case {
                    "L" => Case::Lower,
                    "U" => Case::Upper,
                    _ => panic!("{case} is not a case"),
                };
                let digits = if *digits == "-" { "" } else { digits };
                check_encode(case, &octets(bytes), digits);
            }
            _ => panic!("malformed vector: {line}"),
        }
        count += 1;
    }
    assert_eq!(count, VECTOR_COUNT);
}
