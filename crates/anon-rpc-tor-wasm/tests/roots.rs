use anon_rpc_tor_wasm::roots::{self, ROOTS_FILE};

#[test]
fn every_root_in_the_roots_file_loads() {
    let certs = roots::certificates(ROOTS_FILE).expect("the file splits into certificates");
    let loaded = roots::load(ROOTS_FILE).expect("the file loads");
    assert_eq!(loaded.refused, 0, "a Mozilla root the trust store refuses");
    assert_eq!(usize::from(loaded.added), certs.len());
}
