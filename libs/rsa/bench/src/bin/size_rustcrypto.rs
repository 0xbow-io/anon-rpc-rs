use sha2::Digest as _;

fn hex(text: &str) -> Option<Vec<u8>> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(text.get(i..i + 2)?, 16).ok())
        .collect()
}

fn verify(args: &[String]) -> Option<bool> {
    let [scheme, n, e, message, signature] = args else {
        return None;
    };
    let pss = scheme == "pss";
    let (n, e, message, signature) = (hex(n)?, hex(e)?, hex(message)?, hex(signature)?);
    let key = rsa::PublicKey::new(
        rsa::BoxedUint::from_be_slice_vartime(&n),
        rsa::BoxedUint::from_be_slice_vartime(&e),
    )
    .ok()?;
    let hashed = sha2::Sha256::digest(&message);
    let verified = if pss {
        key.verify(rsa::Pss::<sha2::Sha256>::new(), &hashed, &signature)
    } else {
        key.verify(
            rsa::Pkcs1v15Sign::new::<sha2::Sha256>(),
            &hashed,
            &signature,
        )
    };
    Some(verified.is_ok())
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match verify(&args) {
        Some(true) => std::process::ExitCode::SUCCESS,
        _ => std::process::ExitCode::FAILURE,
    }
}
