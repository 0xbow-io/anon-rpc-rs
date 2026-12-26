fn hex(text: &str) -> Option<Vec<u8>> {
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either).ok()
}

fn verify(args: &[String]) -> Option<bool> {
    let [public_key, message, signature] = args else {
        return None;
    };
    let (public_key, message, signature) = (hex(public_key)?, hex(message)?, hex(signature)?);
    let key =
        ml_dsa_verify::VerifyingKey::decode(ml_dsa_verify::ParameterSet::MlDsa65, &public_key)
            .ok()?;
    Some(key.verify(&message, &[], &signature).is_ok())
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match verify(&args) {
        Some(true) => std::process::ExitCode::SUCCESS,
        _ => std::process::ExitCode::FAILURE,
    }
}
