#![cfg(feature = "sim")]

use anon_rpc_tor_wasm::sim::canary::{CANARIES, arm};
use anon_rpc_tor_wasm::sim::{Fault, Fixture, Plan, Verdict, judge, judge_plan};

const SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 184];

fn env_u64(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().expect(name))
}

fn shrink(seed: u64, fixture: &Fixture) -> Plan {
    let mut plan = Plan::draw(seed);
    for index in 0..plan.gateways.len() {
        let kept = plan.gateways[index];
        plan.gateways[index] = Fault::Healthy;
        if judge_plan(seed, &plan, fixture).is_ok() {
            plan.gateways[index] = kept;
        }
    }
    plan
}

fn digest(verdict: Verdict) -> u64 {
    match verdict {
        Verdict::Pass { digest } | Verdict::Inconclusive { digest } => digest,
    }
}

#[test]
fn committed_seeds_hold_replay_and_catch_every_canary() {
    let fixture = Fixture::load();
    let mut digests = Vec::new();
    for &seed in SEEDS {
        let first = judge(seed, &fixture).unwrap_or_else(|failure| panic!("{failure}"));
        let again = judge(seed, &fixture).unwrap_or_else(|failure| panic!("{failure}"));
        assert_eq!(first, again, "seed {seed} replayed differently");
        digests.push(digest(first));
    }
    digests.sort_unstable();
    digests.dedup();
    assert_eq!(digests.len(), SEEDS.len(), "the digest tells seeds apart");
    let mut uncaught = Vec::new();
    for canary in CANARIES {
        arm(Some(canary.name));
        let caught = SEEDS.iter().find(|&&seed| judge(seed, &fixture).is_err());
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
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds, SIM_SHRINK shrinks each failure"]
fn hunt() {
    let fixture = Fixture::load();
    let from = env_u64("SIM_FROM", 0);
    let count = env_u64("SIM_COUNT", 256);
    let mut failures = Vec::new();
    let (mut passed, mut inconclusive) = (0_u64, 0_u64);
    for seed in from..from + count {
        match judge(seed, &fixture) {
            Ok(Verdict::Pass { .. }) => passed += 1,
            Ok(Verdict::Inconclusive { .. }) => inconclusive += 1,
            Err(failure) if std::env::var_os("SIM_SHRINK").is_some() => {
                failures.push(format!("{failure}\n  shrunk: {:?}", shrink(seed, &fixture)));
            }
            Err(failure) => failures.push(failure),
        }
    }
    println!(
        "pass {passed}, inconclusive {inconclusive}, fail {}",
        failures.len()
    );
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
#[ignore = "re-picks SEEDS: the first seed under SIM_COUNT that catches each canary"]
fn find_seeds() {
    let fixture = Fixture::load();
    let count = env_u64("SIM_COUNT", 512);
    let mut seeds = std::collections::BTreeSet::new();
    for canary in CANARIES {
        arm(Some(canary.name));
        let caught = (0..count).find(|&seed| judge(seed, &fixture).is_err());
        arm(None);
        let seed =
            caught.unwrap_or_else(|| panic!("no seed under {count} catches {}", canary.name));
        assert!(judge(seed, &fixture).is_ok(), "seed {seed} fails unarmed");
        seeds.insert(seed);
    }
    println!(
        "const SEEDS: &[u64] = &{:?};",
        seeds.into_iter().collect::<Vec<_>>()
    );
}
