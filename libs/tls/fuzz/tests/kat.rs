mod aws_lc {
    use tls_client_aws_lc::{EcdhKey, KemKey};
    type Prov = tls_client_aws_lc::AwsLc;
    const P: Prov = tls_client_aws_lc::AwsLc;
    const LIBRARY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/..");
    include!("../../crates/tls-client/tests/body/kat.rs");
}
