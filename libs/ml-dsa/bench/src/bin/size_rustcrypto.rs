fn hex(text: &str) -> Option<Vec<u8>> {
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either).ok()
}

fn verify(args: &[String]) -> Option<bool> {
    use ml_dsa::{EncodedSignature, EncodedVerifyingKey, MlDsa65, Signature, VerifyingKey};
    let [public_key, message, signature] = args else {
        return None;
    };
    let (public_key, message, signature) = (hex(public_key)?, hex(message)?, hex(signature)?);
    let key = VerifyingKey::<MlDsa65>::decode(
        &EncodedVerifyingKey::<MlDsa65>::try_from(&public_key[..]).ok()?,
    );
    let sigma =
        Signature::<MlDsa65>::decode(&EncodedSignature::<MlDsa65>::try_from(&signature[..]).ok()?)?;
    Some(key.verify_with_context(&message, &[], &sigma))
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match verify(&args) {
        Some(true) => std::process::ExitCode::SUCCESS,
        _ => std::process::ExitCode::FAILURE,
    }
}
