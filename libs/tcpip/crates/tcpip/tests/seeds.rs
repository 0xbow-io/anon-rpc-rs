#![cfg(feature = "sim")]

use tcpip::sim::{CANARIES, arm, world};

const SEEDS: &[u64] = &[
    0, 1, 3, 4, 5, 10, 11, 14, 15, 18, 20, 23, 36, 61, 64, 66, 89, 94, 194, 2943, 14833,
];

#[test]
fn committed_seeds_hold_replay_and_catch_every_canary() {
    for &seed in SEEDS {
        let first = world::judge(seed).unwrap_or_else(|failure| panic!("{failure}"));
        let again = world::judge(seed).unwrap_or_else(|failure| panic!("{failure}"));
        assert_eq!(first, again, "seed {seed} replayed differently");
    }
    let mut uncaught = Vec::new();
    for canary in CANARIES {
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
    assert!(
        failures.is_empty(),
        "{} failures:\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}

#[test]
#[ignore = "re-picks SEEDS: the first seed under SIM_COUNT that catches each canary"]
fn find_seeds() {
    let count: u64 = std::env::var("SIM_COUNT").map_or(512, |v| v.parse().expect("SIM_COUNT"));
    let mut seeds = std::collections::BTreeSet::new();
    let mut uncaught = Vec::new();
    for canary in CANARIES {
        arm(Some(canary.name));
        let caught = (0..count).find(|&seed| world::judge(seed).is_err());
        arm(None);
        match caught {
            Some(seed) => {
                assert!(world::judge(seed).is_ok(), "seed {seed} fails unarmed");
                println!("canary {}: seed {seed}", canary.name);
                seeds.insert(seed);
            }
            None => uncaught.push(canary.name),
        }
    }
    println!(
        "const SEEDS: &[u64] = &{:?};",
        seeds.into_iter().collect::<Vec<_>>()
    );
    assert!(
        uncaught.is_empty(),
        "no seed under {count} catches {uncaught:?}"
    );
}

#[test]
#[ignore = "runs SIM_SEED alone, for tracing with SIM_TRACE"]
fn one() {
    let seed: u64 = std::env::var("SIM_SEED").map_or(0, |v| v.parse().expect("SIM_SEED"));
    if let Ok(name) = std::env::var("SIM_CANARY") {
        arm(Some(&name));
    }
    let outcome = world::judge(seed);
    arm(None);
    println!("{outcome:?}");
}
