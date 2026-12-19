use x509_verify::path::{MAX_CANDIDATE_PATHS, MAX_PATH_INTERMEDIATES};
use x509_verify_fuzz::worst_cases;

const MAX_MILLIS: u128 = 250;

fn main() -> std::process::ExitCode {
    let max_signatures = MAX_CANDIDATE_PATHS * (MAX_PATH_INTERMEDIATES + 1);
    let mut ok = true;
    for w in worst_cases() {
        let millis = w.elapsed.as_millis();
        println!(
            "{}: {}, {} us, {} signatures checked (bound {max_signatures})",
            w.name,
            w.verdict,
            w.elapsed.as_micros(),
            w.signatures
        );
        ok &= w.verdict != "ok" && millis <= MAX_MILLIS && w.signatures <= max_signatures;
    }
    if ok {
        std::process::ExitCode::SUCCESS
    } else {
        eprintln!("worst: a case was accepted, took over {MAX_MILLIS} ms or passed the bound");
        std::process::ExitCode::FAILURE
    }
}
