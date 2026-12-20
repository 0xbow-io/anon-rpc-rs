use anon_rpc_tor_sim_arti::kinds;

#[test]
fn committed_kind_vectors_match_arti() {
    let committed = std::fs::read_to_string(kinds::VECTORS).unwrap();
    assert!(
        committed == kinds::render(),
        "run `cargo run --bin kind-vectors` in crates/anon-rpc-tor-sim/arti"
    );
}
