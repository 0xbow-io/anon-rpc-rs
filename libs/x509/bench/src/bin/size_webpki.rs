use std::time::Duration;

use rustls_pki_types::{CertificateDer, ServerName, UnixTime};
use webpki::{EndEntityCert, KeyUsage};

const NOW_UNIX: u64 = 1_796_731_200;

fn main() -> std::process::ExitCode {
    let args: Vec<Vec<u8>> = std::env::args_os()
        .skip(1)
        .map(|arg| std::fs::read(arg).expect("a DER file"))
        .collect();
    let [end_entity, intermediate, root, name] = args.as_slice() else {
        return std::process::ExitCode::FAILURE;
    };
    let root = CertificateDer::from(root.as_slice());
    let leaf = CertificateDer::from(end_entity.as_slice());
    let intermediates = [CertificateDer::from(intermediate.as_slice())];
    let time = UnixTime::since_unix_epoch(Duration::from_secs(NOW_UNIX));
    let verdict = webpki::anchor_from_trusted_cert(&root)
        .ok()
        .and_then(|anchor| {
            let ee = EndEntityCert::try_from(&leaf).ok()?;
            ee.verify_for_usage(
                webpki::ALL_VERIFICATION_ALGS,
                &[anchor],
                &intermediates,
                time,
                KeyUsage::server_auth(),
                None,
                None,
            )
            .ok()?;
            let name = ServerName::try_from(std::str::from_utf8(name).ok()?).ok()?;
            ee.verify_is_valid_for_subject_name(&name).ok()
        });
    if verdict.is_some() {
        std::process::ExitCode::SUCCESS
    } else {
        std::process::ExitCode::FAILURE
    }
}
