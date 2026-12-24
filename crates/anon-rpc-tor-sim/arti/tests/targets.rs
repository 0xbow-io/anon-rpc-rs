use anon_rpc_tor_sim_arti::targets;

#[test]
fn committed_target_vectors_match_arti() {
    let committed = std::fs::read_to_string(targets::VECTORS).unwrap();
    assert!(
        committed == targets::render(),
        "run `cargo run --bin target-vectors` in crates/anon-rpc-tor-sim/arti"
    );
}
