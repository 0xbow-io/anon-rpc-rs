use anon_rpc_tor_wasm::roots::{self, MOZILLA_ROOTS};

#[test]
fn the_bundle_holds_the_mozilla_roots() {
    let certs = roots::certificates(MOZILLA_ROOTS).expect("the bundle splits into certificates");
    let oracle: Vec<&[u8]> = webpki_root_certs::TLS_SERVER_ROOT_CERTS
        .iter()
        .map(AsRef::<[u8]>::as_ref)
        .collect();
    assert!(
        certs == oracle,
        "roots.der differs from webpki-root-certs, octet for octet"
    );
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
    let certs = roots::certificates(MOZILLA_ROOTS).expect("the bundle splits into certificates");
    assert_eq!(
        certs.len(),
        webpki_roots::TLS_SERVER_ROOTS.len(),
        "the bundle and webpki-roots hold the same count"
    );
    let mut limited = 0;
    for der in certs {
        let cert = x509_verify::cert::Certificate::decode(der).expect("a root decodes");
        let ours = tls_client::roots::applied_constraints(&cert).map(contents);
        assert_eq!(
            ours,
            webpki_limit(&cert),
            "a root's applied name constraints differ from webpki-roots; update MOZILLA_APPLIED in libs/tls/crates/tls-client/src/roots/applied.rs"
        );
        limited += usize::from(ours.is_some());
    }
    assert_eq!(
        limited,
        tls_client::roots::MOZILLA_APPLIED.len(),
        "every MOZILLA_APPLIED row names a bundled root"
    );
}
