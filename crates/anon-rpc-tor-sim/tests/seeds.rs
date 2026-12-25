use anon_rpc_tor::sim::{CANARIES, arm};
use anon_rpc_tor_sim::world;

const SEEDS: &[u64] = &[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 24, 30, 31, 33, 34, 50, 52, 53,
    67,
];

#[test]
fn committed_seeds_hold_replay_and_catch_every_canary() {
    for &seed in SEEDS {
        let first = world::judge(seed).unwrap_or_else(|failure| panic!("{failure}"));
        let again = world::judge(seed).unwrap_or_else(|failure| panic!("{failure}"));
        assert_eq!(first, again, "seed {seed} replayed differently");
    }
    let mut uncaught = Vec::new();
    for canary in CANARIES
        .iter()
        .filter(|canary| !canary.name.starts_with("client-"))
    {
        arm(Some(canary.name));
        let caught = SEEDS.iter().find(|&&seed| world::judge(seed).is_err());
        arm(None);
        match caught {
            Some(seed) => println!("canary {}: caught by seed {seed}", canary.name),
            None => uncaught.push(canary.name),
        }
    }
    assert!(
        uncaught.is_empty(),
        "no committed seed catches {uncaught:?}"
    );
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds"]
fn hunt() {
    let from: u64 = std::env::var("SIM_FROM").map_or(0, |v| v.parse().expect("SIM_FROM"));
    let count: u64 = std::env::var("SIM_COUNT").map_or(256, |v| v.parse().expect("SIM_COUNT"));
    let failures: Vec<String> = (from..from + count)
        .filter_map(|seed| world::judge(seed).err())
        .collect();
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
#[ignore = "re-picks SEEDS: the first seed under SIM_COUNT that catches each canary"]
fn find_seeds() {
    let count: u64 = std::env::var("SIM_COUNT").map_or(512, |v| v.parse().expect("SIM_COUNT"));
    let mut seeds = std::collections::BTreeSet::new();
    for canary in CANARIES
        .iter()
        .filter(|canary| !canary.name.starts_with("client-"))
    {
        arm(Some(canary.name));
        let caught = (0..count).find(|&seed| world::judge(seed).is_err());
        arm(None);
        let seed =
            caught.unwrap_or_else(|| panic!("no seed under {count} catches {}", canary.name));
        assert!(world::judge(seed).is_ok(), "seed {seed} fails unarmed");
        seeds.insert(seed);
    }
    println!(
        "const SEEDS: &[u64] = &{:?};",
        seeds.into_iter().collect::<Vec<_>>()
    );
}
