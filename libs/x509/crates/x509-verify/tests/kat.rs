const VERIFIER: tls_client_floor::Floor<()> = tls_client_floor::Floor::new(());
const LIBRARY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

include!("body/kat.rs");
