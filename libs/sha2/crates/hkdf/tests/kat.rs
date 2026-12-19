use hkdf::{Hkdf, HkdfError};
use sha2_hmac::HashFunction;

#[path = "../../../tests/kat_reader.rs"]
#[expect(dead_code, reason = "no line of this crate's functions is unchecked")]
mod reader;

use reader::{Fields, PastUsize, Verdict, by_hash, bytes, length, sized};

const REACH: [(&str, usize); 3] = [("hkdf", 323), ("hkdf-expand", 109), ("hkdf-extract", 31)];

#[test]
fn known_answers() {
    reader::known_answers(&REACH, 0, evaluate);
}

fn evaluate(function: &str, fields: &Fields<'_>) -> Verdict {
    match function {
        "hkdf-extract" => Verdict::Checked((
            Some(by_hash!(fields, H => extract::<H>(fields))),
            Some(bytes(fields["prk"])),
        )),
        "hkdf-expand" => sized(fields, by_hash!(fields, H => expand::<H>(fields)), "okm"),
        "hkdf" => sized(fields, by_hash!(fields, H => hkdf::<H>(fields)), "okm"),
        "constant" | "finish" | "hmac" | "hmac-trunc" | "mgf1" | "pad1024" | "pad512"
        | "sha224" | "sha256" | "sha256-compress" | "sha256-rounds" | "sha384" | "sha512"
        | "sha512-224" | "sha512-256" | "sha512-compress" | "sha512-iv" | "sha512-rounds"
        | "pbkdf2" | "scrypt" | "salsa20-8" | "blockmix" | "romix" => Verdict::Elsewhere,
        _ => panic!("unknown function {function}"),
    }
}

fn extract<H: HashFunction>(fields: &Fields<'_>) -> Vec<u8> {
    let salt = salt(fields);
    let (prk, _) = Hkdf::<H>::extract(salt.as_deref(), &bytes(fields["ikm"]));
    prk.as_ref().to_vec()
}

fn expand<H: HashFunction>(fields: &Fields<'_>) -> Result<Option<Vec<u8>>, PastUsize> {
    let hkdf = Hkdf::<H>::from_prk(&bytes(fields["prk"])).expect("a HashLen PRK");
    let mut okm = vec![0u8; length(fields)?];
    Ok(match hkdf.expand(&bytes(fields["info"]), &mut okm) {
        Ok(()) => Some(okm),
        Err(HkdfError::OutputTooLong) => None,
        Err(error) => panic!("unexpected {error}"),
    })
}

fn hkdf<H: HashFunction>(fields: &Fields<'_>) -> Result<Option<Vec<u8>>, PastUsize> {
    let salt = salt(fields);
    let hkdf = Hkdf::<H>::new(salt.as_deref(), &bytes(fields["ikm"]));
    let mut okm = vec![0u8; length(fields)?];
    Ok(match hkdf.expand(&bytes(fields["info"]), &mut okm) {
        Ok(()) => Some(okm),
        Err(HkdfError::OutputTooLong) => None,
        Err(error) => panic!("unexpected {error}"),
    })
}

fn salt(fields: &Fields<'_>) -> Option<Vec<u8>> {
    match fields["salt"] {
        "none" => None,
        hex => Some(bytes(hex)),
    }
}
