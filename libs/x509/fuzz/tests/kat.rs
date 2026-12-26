const VERIFIER: x509_verify_rustls::AwsLcRs = x509_verify_rustls::AwsLcRs;
const LIBRARY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/..");

include!("../../crates/x509-verify/tests/body/kat.rs");
