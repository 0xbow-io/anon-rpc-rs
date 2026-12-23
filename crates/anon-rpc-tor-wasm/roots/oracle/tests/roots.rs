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

const NATIVE_ROOTS: &[u8] =
    include_bytes!("../../../../../libs/tls-stream/crates/tls-stream/src/roots.der");

fn native_certificates() -> Vec<&'static [u8]> {
    let mut certs = Vec::new();
    let mut at = 0;
    while at < NATIVE_ROOTS.len() {
        let tlv = x509_verify::der::read_tlv(NATIVE_ROOTS, at).expect("a DER certificate");
        certs.push(&NATIVE_ROOTS[at..tlv.end]);
        at = tlv.end;
    }
    certs
}

fn contents(der: &[u8]) -> &[u8] {
    let tlv = x509_verify::der::read_tlv(der, 0).expect("a TLV");
    assert_eq!(tlv.end, der.len(), "one TLV");
    &der[tlv.contents..]
}

fn webpki_limit(cert: &x509_verify::cert::Certificate<'_>) -> Option<&'static [u8]> {
    let rdns = contents(cert.tbs.subject.encoding);
    let spki = contents(cert.tbs.spki.encoding);
    let anchor = webpki_roots::TLS_SERVER_ROOTS
        .iter()
        .find(|a| &*a.subject == rdns && &*a.subject_public_key_info == spki)
        .expect("every bundled root is a webpki-roots anchor");
    anchor.name_constraints.as_deref()
}

#[test]
fn every_bundled_root_carries_its_mozilla_limit() {
    let browser = roots::certificates(ROOTS_FILE).expect("the file splits into certificates");
    let native = native_certificates();
    for (bundle, certs) in [("browser", browser), ("native", native)] {
        assert_eq!(
            certs.len(),
            webpki_roots::TLS_SERVER_ROOTS.len(),
            "the {bundle} roots and webpki-roots hold the same count"
        );
        let mut limited = 0;
        for der in certs {
            let cert = x509_verify::cert::Certificate::decode(der).expect("a root decodes");
            let ours = tls_client::roots::applied_constraints(&cert).map(contents);
            assert_eq!(
                ours,
                webpki_limit(&cert),
                "a {bundle} root's applied name constraints differ from webpki-roots; update MOZILLA_APPLIED in libs/tls/crates/tls-client/src/roots/applied.rs"
            );
            limited += usize::from(ours.is_some());
        }
        assert_eq!(
            limited,
            tls_client::roots::MOZILLA_APPLIED.len(),
            "every MOZILLA_APPLIED row names a {bundle} root"
        );
    }
}
