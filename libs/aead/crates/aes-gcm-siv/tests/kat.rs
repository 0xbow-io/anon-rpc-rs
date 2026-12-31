use aes_gcm_siv::{Aes256GcmSiv, Error, KEY_BYTES, NONCE_BYTES, TAG_BYTES};

const VECTORS: &str = include_str!("rfc8452.txt");
const EXPECTED_CASES: usize = 26;

struct Case {
    key: [u8; KEY_BYTES],
    nonce: [u8; NONCE_BYTES],
    aad: Vec<u8>,
    plaintext: Vec<u8>,
    sealed: Vec<u8>,
}

fn bytes(text: &str) -> Vec<u8> {
    if text == "-" {
        return Vec::new();
    }
    assert!(text.len().is_multiple_of(2), "two digits per octet");
    (0..text.len() / 2)
        .map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).expect("a hex octet"))
        .collect()
}

fn field<'a>(line: &'a str, name: &str) -> &'a str {
    line.split(' ')
        .find_map(|part| part.strip_prefix(name)?.strip_prefix('='))
        .expect("every field on the line")
}

fn cases() -> Vec<Case> {
    VECTORS
        .lines()
        .filter(|line| !line.starts_with('#') && !line.is_empty())
        .map(|line| Case {
            key: bytes(field(line, "key"))
                .try_into()
                .expect("a 32-octet key"),
            nonce: bytes(field(line, "nonce"))
                .try_into()
                .expect("a 12-octet nonce"),
            aad: bytes(field(line, "aad")),
            plaintext: bytes(field(line, "plaintext")),
            sealed: bytes(field(line, "ciphertext")),
        })
        .collect()
}

fn ciphers(key: &[u8; KEY_BYTES]) -> [Aes256GcmSiv; 2] {
    [Aes256GcmSiv::new(key), Aes256GcmSiv::new_portable(key)]
}

#[test]
fn rfc8452_appendix_c() {
    let cases = cases();
    assert_eq!(
        cases.len(),
        EXPECTED_CASES,
        "every case of appendices C.2 and C.3"
    );
    for case in &cases {
        for cipher in ciphers(&case.key) {
            let sealed = cipher
                .seal(&case.nonce, &case.aad, &case.plaintext)
                .expect("seals");
            assert_eq!(sealed, case.sealed, "seal");
            let opened = cipher
                .open(&case.nonce, &case.aad, &case.sealed)
                .expect("opens");
            assert_eq!(opened, case.plaintext, "open");
            for at in [0, case.sealed.len() - 1, case.sealed.len() - TAG_BYTES] {
                let mut forged = case.sealed.clone();
                forged[at] ^= 1;
                assert_eq!(
                    cipher.open(&case.nonce, &case.aad, &forged),
                    Err(Error::Unauthentic),
                    "a flipped octet {at} is refused"
                );
            }
            let (text, tag) = case.sealed.split_at(case.sealed.len() - TAG_BYTES);
            let mut buffer = text.to_vec();
            let mut wrong = <[u8; TAG_BYTES]>::try_from(tag).expect("a tag");
            wrong[TAG_BYTES - 1] ^= 0x80;
            assert_eq!(
                cipher.open_in_place_detached(&case.nonce, &case.aad, &mut buffer, &wrong),
                Err(Error::Unauthentic)
            );
            assert!(
                buffer.iter().all(|&b| b == 0),
                "a refused open leaves no plaintext"
            );
        }
    }
}
