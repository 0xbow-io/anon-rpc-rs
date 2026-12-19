use scrypt::{ScryptBlock, ScryptCost, scrypt};

#[path = "../../../tests/kat_reader.rs"]
#[expect(
    unused_imports,
    unused_macros,
    reason = "scrypt is SHA-256's alone, so its lines name no hash for `by_hash`"
)]
mod reader;

use reader::{Fields, PastUsize, Verdict, bytes, length, sized};

const REACH: [(&str, usize); 1] = [("scrypt", 3)];

const SKIPPED: usize = 3;

#[test]
fn known_answers() {
    reader::known_answers(&REACH, SKIPPED, evaluate);
}

fn evaluate(function: &str, fields: &Fields<'_>) -> Verdict {
    match function {
        "scrypt" => sized(fields, scrypt_key(fields), "dk"),
        "salsa20-8" | "blockmix" | "romix" => Verdict::Unchecked,
        "constant" | "finish" | "hmac" | "hmac-trunc" | "mgf1" | "pad1024" | "pad512"
        | "sha224" | "sha256" | "sha256-compress" | "sha256-rounds" | "sha384" | "sha512"
        | "sha512-224" | "sha512-256" | "sha512-compress" | "sha512-iv" | "sha512-rounds"
        | "hkdf" | "hkdf-expand" | "hkdf-extract" | "pbkdf2" => Verdict::Elsewhere,
        _ => panic!("unknown function {function}"),
    }
}

fn scrypt_key(fields: &Fields<'_>) -> Result<Option<Vec<u8>>, PastUsize> {
    let n: u64 = fields["n"].parse().expect("N");
    let cost = ScryptCost {
        log_n: n.trailing_zeros(),
        r: fields["r"].parse().expect("r"),
        p: fields["p"].parse().expect("p"),
    };
    assert!(n.is_power_of_two(), "N is a power of two");
    let mut dk = vec![0u8; length(fields)?];
    let Ok(blocks) = cost.scratch_blocks() else {
        return Ok(None);
    };
    let mut scratch = vec![ScryptBlock::default(); blocks];
    let password = bytes(fields["password"]);
    Ok(
        match scrypt(
            &password,
            &bytes(fields["salt"]),
            cost,
            &mut scratch,
            &mut dk,
        ) {
            Ok(()) => Some(dk),
            Err(_) => None,
        },
    )
}
