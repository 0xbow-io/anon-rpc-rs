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
    let key = rsa_verify::PublicKey::new(&n, &e).ok()?;
    let verified = if pss {
        rsa_verify::tls::RSA_PSS_RSAE_SHA256.verify(&key, &message, &signature)
    } else {
        rsa_verify::tls::RSA_PKCS1_SHA256.verify(&key, &message, &signature)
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
