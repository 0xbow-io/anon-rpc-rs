use anon_rpc_tor_wasm::roots::{self, MOZILLA_ROOTS};
use tls_client::roots::Root;

fn same(prepared: &Root<'_>, parsed: &Root<'_>) -> bool {
    prepared.der() == parsed.der()
        && prepared.rdns() == parsed.rdns()
        && prepared.subject() == parsed.subject()
        && prepared.applied() == parsed.applied()
}

#[test]
fn the_prepared_table_is_a_fresh_parse_of_the_bundle() {
    let prepared = roots::mozilla();
    let parsed = roots::parse(MOZILLA_ROOTS).expect("every root in the bundle parses");
    let table = prepared.prepared_roots();
    let fresh = parsed.added_roots();
    assert!(prepared.added_roots().is_empty());
    assert_eq!(table.len(), fresh.len());
    assert_eq!(
        table.len(),
        roots::certificates(MOZILLA_ROOTS)
            .expect("the bundle splits")
            .len()
    );
    for (i, (row, root)) in table.iter().zip(fresh).enumerate() {
        assert!(same(row, root), "root {i} differs from the bundle's parse");
    }
    let applied = table.iter().filter(|row| row.applied().is_some()).count();
    assert_eq!(applied, 1, "the TUBITAK root keeps its .tr constraint");
}
