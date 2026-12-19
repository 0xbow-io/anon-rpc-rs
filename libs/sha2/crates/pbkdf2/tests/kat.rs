use pbkdf2::{Pbkdf2Error, pbkdf2};
use sha2_hmac::HashFunction;

#[path = "../../../tests/kat_reader.rs"]
#[expect(dead_code, reason = "no line of this crate's functions is unchecked")]
mod reader;

use reader::{Fields, PastUsize, Verdict, by_hash, bytes, length, sized};

const REACH: [(&str, usize); 1] = [("pbkdf2", 8)];

const LONGEST_DERIVED: usize = 1 << 20;

#[test]
fn known_answers() {
    reader::known_answers(&REACH, 0, evaluate);
}

fn evaluate(function: &str, fields: &Fields<'_>) -> Verdict {
    match function {
        "pbkdf2" => sized(fields, by_hash!(fields, H => derive::<H>(fields)), "dk"),
        "constant" | "finish" | "hmac" | "hmac-trunc" | "mgf1" | "pad1024" | "pad512"
        | "sha224" | "sha256" | "sha256-compress" | "sha256-rounds" | "sha384" | "sha512"
        | "sha512-224" | "sha512-256" | "sha512-compress" | "sha512-iv" | "sha512-rounds"
        | "hkdf" | "hkdf-expand" | "hkdf-extract" | "scrypt" | "salsa20-8" | "blockmix"
        | "romix" => Verdict::Elsewhere,
        _ => panic!("unknown function {function}"),
    }
}

fn derive<H: HashFunction>(fields: &Fields<'_>) -> Result<Option<Vec<u8>>, PastUsize> {
    let len = length(fields)?;
    if len > LONGEST_DERIVED && pbkdf2::length_accepted::<H>(len) {
        return Ok(Some(Vec::new()));
    }
    let mut dk = vec![0u8; len];
    let c = fields["c"].parse().expect("an iteration count");
    Ok(
        match pbkdf2::<H>(
            &bytes(fields["password"]),
            &bytes(fields["salt"]),
            c,
            &mut dk,
        ) {
            Ok(()) => Some(dk),
            Err(Pbkdf2Error::OutputTooLong | Pbkdf2Error::NoIterations) => None,
        },
    )
}
