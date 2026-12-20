use ct_base64::{Alphabet, Base64, Base64Unpadded, Base64UrlUnpadded, Encoding, Error};

const VECTORS: &str = include_str!("../../../vectors/base64.txt");
const VECTOR_COUNT: usize = 12598;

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
        "S" => Alphabet::Standard,
        "U" => Alphabet::UrlUnpadded,
        "N" => Alphabet::StandardUnpadded,
        _ => panic!("{text} is not an alphabet"),
    }
}

fn check_encode(alphabet: Alphabet, bytes: &[u8], text: &[u8]) {
    let (string, len, into) = match alphabet {
        Alphabet::Standard => (
            Base64::encode_string(bytes),
            Base64::encoded_len(bytes.len()),
            into::<Base64>(bytes),
        ),
        Alphabet::UrlUnpadded => (
            Base64UrlUnpadded::encode_string(bytes),
            Base64UrlUnpadded::encoded_len(bytes.len()),
            into::<Base64UrlUnpadded>(bytes),
        ),
        Alphabet::StandardUnpadded => (
            Base64Unpadded::encode_string(bytes),
            Base64Unpadded::encoded_len(bytes.len()),
            into::<Base64Unpadded>(bytes),
        ),
    };
    assert_eq!(string.as_bytes(), text, "encode {bytes:02x?}");
    assert_eq!(ct_base64::encode(bytes, alphabet).as_bytes(), text);
    assert_eq!(len, text.len());
    assert_eq!(ct_base64::text_len(bytes.len(), alphabet), text.len());
    assert_eq!(into, text);
    let mut long = vec![0u8; text.len() + 1];
    assert_eq!(
        ct_base64::encode_to_slice(bytes, &mut long, alphabet),
        Err(Error::InvalidLength)
    );
}

fn into<E: Encoding>(bytes: &[u8]) -> Vec<u8> {
    let mut text = vec![0; E::encoded_len(bytes.len())];
    E::encode_into(bytes, &mut text);
    text
}

fn check_decode(alphabet: Alphabet, text: &[u8], want: &Result<Vec<u8>, Error>) {
    assert_eq!(
        &ct_base64::decode(text, alphabet),
        want,
        "decode {text:02x?}"
    );
    assert_eq!(
        &ct_base64::vartime_decode_in_place(text.to_vec(), alphabet),
        want,
        "vartime_decode_in_place {text:02x?}"
    );
    if let Ok(text) = std::str::from_utf8(text) {
        let got = match alphabet {
            Alphabet::Standard => Base64::decode_vec(text),
            Alphabet::UrlUnpadded => Base64UrlUnpadded::decode_vec(text),
            Alphabet::StandardUnpadded => Base64Unpadded::decode_vec(text),
        };
        assert_eq!(&got, want, "decode_vec {text:?}");
    }
}

#[test]
fn every_known_answer_holds() {
    let mut count = 0;
    for line in VECTORS.lines().filter(|line| !line.starts_with('#')) {
        let fields: Vec<&str> = line.split(' ').collect();
        let [op, alphabet_name, input, expected] = fields.as_slice() else {
            panic!("malformed vector {line}");
        };
        let alphabet = alphabet(alphabet_name);
        match *op {
            "enc" => check_encode(alphabet, &octets(input), &octets(expected)),
            "dec" => {
                let want = match *expected {
                    "bad" => Err(Error::InvalidEncoding),
                    bytes => Ok(octets(bytes)),
                };
                check_decode(alphabet, &octets(input), &want);
            }
            "opt" => {
                assert_eq!(alphabet, Alphabet::Standard, "{line}");
                let want = match *expected {
                    "bad" => Err(Error::InvalidEncoding),
                    bytes => Ok(octets(bytes)),
                };
                assert_eq!(
                    ct_base64::decode_padding_optional(&octets(input)),
                    want,
                    "{line}"
                );
            }
            _ => panic!("unknown op in {line}"),
        }
        count += 1;
    }
    assert_eq!(count, VECTOR_COUNT);
}

#[test]
fn errors_name_themselves() {
    assert_eq!(
        Error::InvalidEncoding.to_string(),
        "Base64 text doesn't decode: it has a symbol outside the alphabet, a length \
         no encoding has, padding out of place, or bits set past the last byte; pass the text \
         exactly as an encoder wrote it"
    );
    assert_eq!(
        Error::InvalidLength.to_string(),
        "Base64 output buffer isn't the encoded length; size it to \
         `text_len(input.len(), alphabet)` bytes"
    );
}
