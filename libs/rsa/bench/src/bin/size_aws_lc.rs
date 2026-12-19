use aws_lc_rs::signature::{self, RsaPublicKeyComponents};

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
    let params = if pss {
        &signature::RSA_PSS_2048_8192_SHA256
    } else {
        &signature::RSA_PKCS1_2048_8192_SHA256
    };
    let key = RsaPublicKeyComponents { n: &n, e: &e };
    Some(key.verify(params, &message, &signature).is_ok())
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match verify(&args) {
        Some(true) => std::process::ExitCode::SUCCESS,
        _ => std::process::ExitCode::FAILURE,
    }
}
