use x509_verify::DateTime;
use x509_verify::cert::Certificate;
use x509_verify::path::{ReferenceId, TrustAnchor, verify_server};
use x509_verify_rustls::AwsLcRs;

fn main() -> std::process::ExitCode {
    let args: Vec<Vec<u8>> = std::env::args_os()
        .skip(1)
        .map(|arg| std::fs::read(arg).expect("a DER file"))
        .collect();
    let [end_entity, intermediate, root, name] = args.as_slice() else {
        return std::process::ExitCode::FAILURE;
    };
    let now = DateTime {
        year: 2026,
        month: 12,
        day: 8,
        hour: 12,
        minute: 0,
        second: 0,
    };
    let verdict = Certificate::decode(root)
        .and_then(|root| TrustAnchor::from_certificate(&root).map(|anchor| (root, anchor)))
        .and_then(|(_, anchor)| {
            verify_server(
                &AwsLcRs,
                &[anchor],
                end_entity,
                &[intermediate.as_slice()],
                now,
                ReferenceId::Dns(name),
            )
        });
    if verdict.is_ok() {
        std::process::ExitCode::SUCCESS
    } else {
        std::process::ExitCode::FAILURE
    }
}
