fn hex(text: &str) -> Option<Vec<u8>> {
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either).ok()
}

fn verify(args: &[String]) -> Option<bool> {
    use fips204::ml_dsa_65 as m;
    use fips204::traits::{SerDes as _, Verifier as _};
    let [public_key, message, signature] = args else {
        return None;
    };
    let (public_key, message, signature) = (hex(public_key)?, hex(message)?, hex(signature)?);
    let key = m::PublicKey::try_from_bytes(public_key.try_into().ok()?).ok()?;
    Some(key.verify(&message, &signature.try_into().ok()?, &[]))
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match verify(&args) {
        Some(true) => std::process::ExitCode::SUCCESS,
        _ => std::process::ExitCode::FAILURE,
    }
}
