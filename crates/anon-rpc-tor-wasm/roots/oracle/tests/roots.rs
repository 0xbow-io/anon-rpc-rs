use anon_rpc_tor_wasm::roots::{self, ROOTS_FILE};

const PATH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../webpki-root-certs.bin");

fn oracle() -> Vec<u8> {
    let certs: Vec<&[u8]> = webpki_root_certs::TLS_SERVER_ROOT_CERTS
        .iter()
        .map(AsRef::<[u8]>::as_ref)
        .collect();
    roots::encode(&certs)
}

#[test]
fn the_roots_file_holds_the_mozilla_roots() {
    let expected = oracle();
    if std::env::var_os("ROOTS_WRITE").is_some() {
        std::fs::write(PATH, &expected).expect("the roots file is writable");
        return;
    }
    assert!(
        ROOTS_FILE == expected.as_slice(),
        "roots/webpki-root-certs.bin differs from webpki-root-certs; rerun with ROOTS_WRITE=1"
    );
    let certs = roots::certificates(ROOTS_FILE).expect("the file splits into certificates");
    assert_eq!(certs.len(), webpki_root_certs::TLS_SERVER_ROOT_CERTS.len());
}
