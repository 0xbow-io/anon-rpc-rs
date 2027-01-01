#![cfg(feature = "sim")]

use anon_rpc_catalog::losses::{LOSSES, Loss, WHOLE_REPLY};
use anon_rpc_tor::kind::Kind;
use anon_rpc_tor_wasm::http::Scheme;
use anon_rpc_tor_wasm::sim::boot::judge_boot;
use anon_rpc_tor_wasm::sim::canary::{CANARIES, arm};
use anon_rpc_tor_wasm::sim::hold::judge_crowd;
use anon_rpc_tor_wasm::sim::http::{Cut, judge_http, lose};
use anon_rpc_tor_wasm::sim::keys::judge_keys;
use anon_rpc_tor_wasm::sim::stall::judge_stall;
use anon_rpc_tor_wasm::sim::{Fault, Fixture, Plan, Verdict, judge, judge_plan};

const SEEDS: &[u64] = &[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 16, 17, 19, 23, 25, 27, 28, 32, 36, 45, 62, 68, 90, 91,
    94, 95, 97, 121, 125, 246, 267, 593, 728, 1187, 1571, 1701, 1705, 2161, 2166, 3234, 3477, 4937,
];
const HTTP_SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 66, 107];
const STALL_SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7];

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

fn fixed(fixture: &Fixture) -> Option<String> {
    let crowd = judge_crowd().is_err().then_some("the crowd");
    let keys = || judge_keys(0).is_err().then_some("the keys");
    let boot = || judge_boot(0, fixture).is_err().then_some("the boot");
    crowd.or_else(keys).or_else(boot).map(String::from)
}

fn digest(verdict: Verdict) -> u64 {
    match verdict {
        Verdict::Pass { digest } | Verdict::Inconclusive { digest } => digest,
    }
}

#[test]
fn a_hostile_gateway_neither_stalls_nor_steers_a_start() {
    let fixture = Fixture::load();
    for seed in 0..4 {
        judge_boot(seed, &fixture).unwrap_or_else(|failure| panic!("{failure}"));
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
    let mut http_digests = Vec::new();
    for &seed in HTTP_SEEDS {
        let first = judge_http(seed).unwrap_or_else(|failure| panic!("{failure}"));
        let again = judge_http(seed).unwrap_or_else(|failure| panic!("{failure}"));
        assert_eq!(first, again, "http seed {seed} replayed differently");
        http_digests.push(digest(first));
        judge_keys(seed).unwrap_or_else(|failure| panic!("{failure}"));
    }
    http_digests.sort_unstable();
    http_digests.dedup();
    assert_eq!(
        http_digests.len(),
        HTTP_SEEDS.len(),
        "the digest tells http seeds apart"
    );
    let mut stall_digests = Vec::new();
    for &seed in STALL_SEEDS {
        let first = judge_stall(seed).unwrap_or_else(|failure| panic!("{failure}"));
        let again = judge_stall(seed).unwrap_or_else(|failure| panic!("{failure}"));
        assert_eq!(first, again, "stall seed {seed} replayed differently");
        stall_digests.push(digest(first));
    }
    stall_digests.sort_unstable();
    stall_digests.dedup();
    assert_eq!(
        stall_digests.len(),
        STALL_SEEDS.len(),
        "the digest tells stall seeds apart"
    );
    let mut uncaught = Vec::new();
    for canary in CANARIES {
        arm(Some(canary.name));
        let caught = HTTP_SEEDS
            .iter()
            .find(|&&seed| judge_http(seed).is_err())
            .map(|seed| format!("http seed {seed}"))
            .or_else(|| {
                STALL_SEEDS
                    .iter()
                    .find(|&&seed| judge_stall(seed).is_err())
                    .map(|seed| format!("stall seed {seed}"))
            })
            .or_else(|| {
                SEEDS
                    .iter()
                    .find(|&&seed| judge(seed, &fixture).is_err())
                    .map(|seed| format!("seed {seed}"))
            })
            .or_else(|| fixed(&fixture));
        arm(None);
        match caught {
            Some(seed) => println!("canary {}: caught by {seed}", canary.name),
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
        if let Err(failure) = judge_http(seed) {
            failures.push(failure);
        }
        if let Err(failure) = judge_stall(seed) {
            failures.push(failure);
        }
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
    let mut http_seeds = std::collections::BTreeSet::new();
    let mut stall_seeds = std::collections::BTreeSet::new();
    for canary in CANARIES {
        arm(Some(canary.name));
        let http = (0..count).find(|&seed| judge_http(seed).is_err());
        let stall = http
            .is_none()
            .then(|| (0..count).find(|&seed| judge_stall(seed).is_err()))
            .flatten();
        let world = (http.is_none() && stall.is_none())
            .then(|| (0..count).find(|&seed| judge(seed, &fixture).is_err()))
            .flatten();
        arm(None);
        match (http, stall, world) {
            (Some(seed), _, _) => {
                assert!(judge_http(seed).is_ok(), "http seed {seed} fails unarmed");
                http_seeds.insert(seed);
            }
            (None, Some(seed), _) => {
                assert!(judge_stall(seed).is_ok(), "stall seed {seed} fails unarmed");
                stall_seeds.insert(seed);
            }
            (None, None, Some(seed)) => {
                assert!(judge(seed, &fixture).is_ok(), "seed {seed} fails unarmed");
                seeds.insert(seed);
            }
            (None, None, None) => panic!("no seed under {count} catches {}", canary.name),
        }
    }
    println!(
        "const SEEDS: &[u64] = &{:?};\nconst HTTP_SEEDS: &[u64] = &{:?};\nconst STALL_SEEDS: &[u64] = &{:?};",
        seeds.into_iter().collect::<Vec<_>>(),
        http_seeds.into_iter().collect::<Vec<_>>(),
        stall_seeds.into_iter().collect::<Vec<_>>()
    );
}

fn cut(loss: &Loss) -> Cut {
    let end = loss.end.map(|name| {
        let named = Kind::ALL.iter().find(|kind| kind.name() == name);
        *named.unwrap_or_else(|| panic!("{}: no kind {name}", loss.name))
    });
    Cut {
        scheme: if loss.https {
            Scheme::Https
        } else {
            Scheme::Http
        },
        connected: loss.connected,
        reused: loss.reused.then_some(WHOLE_REPLY),
        reply: loss.reply,
        end,
    }
}

#[test]
fn only_a_stream_lost_before_any_request_byte_is_an_exit_failure() {
    let mut wrong = Vec::new();
    for loss in LOSSES {
        let error = lose(&cut(loss)).unwrap_or_else(|why| panic!("{}: {why}", loss.name));
        let got = (error.code(), error.tor_kind());
        let wanted = (loss.code, loss.kind);
        if got != wanted {
            wrong.push(format!("{}: {got:?}, expected {wanted:?}", loss.name));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {} rows:\n{}",
        wrong.len(),
        LOSSES.len(),
        wrong.join("\n")
    );
}

#[test]
fn a_crowd_of_slow_readers_fails_the_oldest_hold_first() {
    judge_crowd().unwrap_or_else(|failure| panic!("{failure}"));
}
