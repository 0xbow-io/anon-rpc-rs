#![expect(
    clippy::unwrap_used,
    reason = "a snapshot that does not parse fails the test loudly"
)]

use anon_rpc_nox::directory::{Pinned, seed_from_pinned};
use anon_rpc_nox::exit_rules::{Refusal, check_target};
use anon_rpc_nox::pinned::PINNED;
use anon_rpc_nox::topology::{LAYER_ENTRY, LAYER_EXIT, LAYER_MIX, fingerprint_of, parse_seed};

const SEED: &[u8] = include_bytes!("vectors/seed-2026-12-31.json");

#[test]
fn the_live_seed_snapshot_parses_and_checks() {
    let seed = parse_seed(SEED).unwrap();
    assert_eq!(seed.members.len(), 10);
    assert_eq!(fingerprint_of(&seed.members), seed.fingerprint);
    let count = |layer| {
        seed.members
            .iter()
            .filter(|member| member.layer == layer)
            .count()
    };
    assert_eq!(
        (count(LAYER_ENTRY), count(LAYER_MIX), count(LAYER_EXIT)),
        (3, 4, 3)
    );
    assert!(
        seed.members
            .iter()
            .filter(|member| member.layer == LAYER_EXIT)
            .all(|member| member.tunnel)
    );
    assert!(
        seed.members
            .iter()
            .filter(|member| member.layer == LAYER_ENTRY)
            .all(|member| member.ingress_host().is_some())
    );
}

#[test]
fn the_pinned_snapshot_matches_its_seed() {
    let pinned: &Pinned = &PINNED;
    let seed = parse_seed(SEED).unwrap();
    let rebuilt = seed_from_pinned(pinned, seed.block_number, seed.timestamp);
    assert_eq!(rebuilt.fingerprint, seed.fingerprint);
    for (pin, member) in rebuilt.members.iter().zip(&seed.members) {
        assert_eq!(pin.address, member.address);
        assert_eq!(pin.sphinx_key, member.sphinx_key);
        assert_eq!(pin.layer, member.layer);
        assert_eq!(pin.url, member.url);
    }
}

#[test]
fn a_tampered_seed_is_refused() {
    let text = core::str::from_utf8(SEED).unwrap();
    let swapped = text.replacen("\"layer\":2", "\"layer\":1", 1);
    assert!(parse_seed(swapped.as_bytes()).is_err());
    let unsorted = text.replacen("0x03a42846", "0xff042846", 1);
    assert!(parse_seed(unsorted.as_bytes()).is_err());
    let schema = text.replacen("\"schema_version\":2", "\"schema_version\":1", 1);
    assert!(parse_seed(schema.as_bytes()).is_err());
}

#[test]
fn exit_target_rules_match_the_exit_policy() {
    assert_eq!(check_target("rpc.example.org", 443), Ok(()));
    for host in [
        "134744072",
        "8.8.2056",
        "10.0.0.1",
        "a..b",
        "",
        "under_score.org",
    ] {
        assert_eq!(check_target(host, 443), Err(Refusal::Host), "{host}");
    }
    assert_eq!(check_target("rpc.example.org", 8545), Err(Refusal::Port));
}
