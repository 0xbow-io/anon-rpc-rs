use tls_client::roots::Root;
use tls_stream::TlsConfig;

const BUNDLE: &[u8] = include_bytes!("../src/roots.der");

fn same(prepared: &Root<'_>, parsed: &Root<'_>) -> bool {
    prepared.der() == parsed.der()
        && prepared.rdns() == parsed.rdns()
        && prepared.subject() == parsed.subject()
        && prepared.applied() == parsed.applied()
}

#[test]
fn the_prepared_table_is_a_fresh_parse_of_the_bundle() {
    let prepared = TlsConfig::mozilla().expect("the prepared roots");
    let parsed = TlsConfig::from_der_roots(BUNDLE).expect("the bundle parses");
    let table = prepared.roots().prepared_roots();
    let fresh = parsed.roots().added_roots();
    assert!(prepared.roots().added_roots().is_empty());
    assert!(parsed.roots().prepared_roots().is_empty());
    assert_eq!(table.len(), fresh.len());
    assert_eq!(prepared.root_count(), parsed.root_count());
    for (i, (row, root)) in table.iter().zip(fresh).enumerate() {
        assert!(same(row, root), "root {i} differs from the bundle's parse");
    }
    let applied = table.iter().filter(|row| row.applied().is_some()).count();
    assert_eq!(applied, 1, "the TUBITAK root keeps its .tr constraint");
}
