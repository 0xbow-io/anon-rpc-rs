use x509_verify_fuzz::presented;

fn main() -> std::process::ExitCode {
    let Some(path) = std::env::args().nth(1) else {
        eprintln!("usage: chain <input>");
        return std::process::ExitCode::FAILURE;
    };
    match std::fs::read(&path) {
        Ok(data) => {
            print!("{}", presented(&data));
            std::process::ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{path}: {e}");
            std::process::ExitCode::FAILURE
        }
    }
}
