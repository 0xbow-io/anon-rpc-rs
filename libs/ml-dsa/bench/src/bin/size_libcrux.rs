fn hex(text: &str) -> Option<Vec<u8>> {
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either).ok()
}

fn verify(args: &[String]) -> Option<bool> {
    use libcrux_ml_dsa::ml_dsa_65 as m;
    let [public_key, message, signature] = args else {
        return None;
    };
    let (public_key, message, signature) = (hex(public_key)?, hex(message)?, hex(signature)?);
    let key = libcrux_ml_dsa::MLDSAVerificationKey::new(public_key.try_into().ok()?);
    let sig = libcrux_ml_dsa::MLDSASignature::new(signature.try_into().ok()?);
    Some(m::verify(&key, &message, &[], &sig).is_ok())
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match verify(&args) {
        Some(true) => std::process::ExitCode::SUCCESS,
        _ => std::process::ExitCode::FAILURE,
    }
}
