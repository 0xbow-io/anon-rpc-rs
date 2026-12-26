mod arti;
mod close;
mod disk;
mod guards;
mod plan;
mod relays;
mod run;
mod skew;
mod slow;
mod storage;
mod upgrade;
mod upload;
mod verdict;

use anon_rpc_tor_native::sim::CANARIES;

use crate::close::{CLOSE_SEEDS, close_checks};
use crate::guards::{GUARD_SEEDS, guard_checks};
use crate::plan::{Fault, GROUPS, Plan, burst, plan, refresh_plan, refusing, shrink_steps};
use crate::run::{Opened, Outcome, run};
use crate::skew::{SKEW_SEEDS, skewed_restart_check};
use crate::slow::{SLOW_SEEDS, slow_checks};
use crate::storage::{STORAGE_SEEDS, storage_checks};
use crate::upload::{UPLOAD_SEEDS, upload_checks};
use crate::verdict::{Verdict, refused_before_connected, verdict};

const SEEDS: &[u64] = &[
    0, 1, 3, 4, 5, 7, 8, 10, 13, 14, 15, 17, 18, 19, 20, 24, 42, 91, 95, 1009, NO_NETWORK,
];

const NO_NETWORK: u64 = anon_rpc_tor_sim::client::OUTAGE_SEEDS_FROM;

fn env(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().expect("a number"))
}

fn armed_from_env() -> Option<&'static str> {
    let wanted = std::env::var("SIM_CANARY").ok()?;
    let canary = CANARIES.iter().find(|canary| canary.name == wanted);
    Some(canary.expect("a known canary").name)
}

fn judged(seed: u64, plan: Plan, armed: Option<&'static str>) -> (Outcome, Verdict) {
    let outcome = run(seed, plan, armed);
    let verdict = verdict(&outcome);
    if std::env::var_os("SIM_TRACE").is_some() {
        println!(
            "seed {seed} {:?}: {verdict:?}\n{:#?}",
            outcome.plan, outcome.observed
        );
    }
    (outcome, verdict)
}

fn shrink(seed: u64, mut plan: Plan, armed: Option<&'static str>) -> Plan {
    for _ in 0..64 {
        let smaller = shrink_steps(&plan)
            .into_iter()
            .find(|smaller| matches!(judged(seed, smaller.clone(), armed).1, Verdict::Fail(_)));
        match smaller {
            Some(smaller) => plan = smaller,
            None => break,
        }
    }
    plan
}

#[test]
fn committed_seeds_replay_and_hold() {
    let mut passed = 0;
    for &seed in SEEDS {
        let (first, verdict) = judged(seed, plan(seed), None);
        let (again, _) = judged(seed, plan(seed), None);
        assert_eq!(
            first.digest, again.digest,
            "seed {seed} replayed differently"
        );
        println!(
            "seed {seed} {:?}: boot {} ms, done {} ms, {verdict:?}",
            first.plan.fault, first.observed.boot_ms, first.observed.done_ms
        );
        match verdict {
            Verdict::Fail(reason) => panic!("seed {seed} failed: {reason}"),
            Verdict::Pass(_) => passed += 1,
            Verdict::Inconclusive(_) => {}
        }
    }
    assert!(passed > 0, "no committed seed passed");
}

const REFRESH_SEEDS: &[u64] = &[1, 3, 8, 13, 14, 21];

#[test]
fn a_refresh_appends_and_a_restart_loads_what_it_stored_whole() {
    for &seed in REFRESH_SEEDS {
        let (first, verdict) = judged(seed, refresh_plan(seed), None);
        let (again, _) = judged(seed, refresh_plan(seed), None);
        assert_eq!(
            first.digest, again.digest,
            "refresh seed {seed} replayed differently"
        );
        println!(
            "refresh seed {seed} {:?}: {:?}, {verdict:?}",
            first.plan.refresh, first.observed.refresh
        );
        assert!(
            matches!(verdict, Verdict::Pass(_)),
            "refresh seed {seed}: {verdict:?}"
        );
    }
}

#[test]
#[ignore = "lists the refresh plans' verdicts for the first SIM_COUNT seeds"]
fn refresh_hunt() {
    for seed in 0..env("SIM_COUNT", 64) {
        let (outcome, verdict) = judged(seed, refresh_plan(seed), armed_from_env());
        println!(
            "refresh seed {seed} {:?}: {verdict:?}",
            outcome.plan.refresh
        );
    }
}

const BURST_SEEDS: &[u64] = &[0, 1, 2];
const BURST_LAUNCHES_PER_GROUP_MAX: u64 = 3;

#[test]
fn a_burst_of_opens_before_bootstrap_answers_every_open() {
    for &seed in BURST_SEEDS {
        let (first, verdict) = judged(seed, burst(seed), None);
        let (again, _) = judged(seed, burst(seed), None);
        assert_eq!(
            first.digest, again.digest,
            "burst seed {seed} replayed differently"
        );
        let launches = first
            .observed
            .spans
            .iter()
            .filter(|span| span.component == "circuit" && span.event == "launch")
            .count();
        println!(
            "burst seed {seed}: boot {} ms, done {} ms, {launches} launches, {verdict:?}",
            first.observed.boot_ms, first.observed.done_ms
        );
        if let Verdict::Fail(reason) = verdict {
            panic!("burst seed {seed} failed: {reason}");
        }
        assert!(
            u64::try_from(launches).expect("few") <= GROUPS * BURST_LAUNCHES_PER_GROUP_MAX,
            "burst seed {seed} launched {launches} circuits for {GROUPS} isolation groups"
        );
        assert!(
            matches!(verdict, Verdict::Pass(_)),
            "burst seed {seed}: {verdict:?}"
        );
    }
}

const REFUSING_SEEDS: &[u64] = &[0, 1, 2];

#[test]
fn a_stream_the_exit_refuses_before_connected_reads_its_kind() {
    for &seed in REFUSING_SEEDS {
        let (outcome, verdict) = judged(seed, refusing(seed), None);
        let refused = outcome
            .observed
            .opens
            .values()
            .filter(|opened| refused_before_connected(opened))
            .count();
        println!(
            "refusing seed {seed}: {refused} of {} opens refused, {verdict:?}",
            outcome.plan.opens.len()
        );
        assert!(
            matches!(verdict, Verdict::Pass(_)),
            "refusing seed {seed}: {verdict:?}"
        );
        assert_eq!(
            refused,
            outcome.plan.opens.len(),
            "refusing seed {seed}: every open meets a refusing exit"
        );
    }
}

#[test]
fn a_closing_driver_flushes_once_and_ends_by_its_limit() {
    for &seed in CLOSE_SEEDS {
        if let Err(reason) = close_checks(seed, None) {
            panic!("{reason}");
        }
    }
}

#[test]
fn a_large_upload_waits_for_room_without_stalling_the_driver() {
    for &seed in UPLOAD_SEEDS {
        if let Err(reason) = upload_checks(seed, None) {
            panic!("{reason}");
        }
    }
}

#[test]
fn a_restart_on_a_clock_days_fast_reports_the_skew_at_once() {
    for &seed in SKEW_SEEDS {
        if let Err(reason) = skewed_restart_check(seed, None) {
            panic!("{reason}");
        }
    }
}

#[test]
fn a_slow_reader_holds_back_without_stalling_its_circuit() {
    for &seed in SLOW_SEEDS {
        if let Err(reason) = slow_checks(seed, None) {
            panic!("{reason}");
        }
    }
}

#[test]
fn every_canary_is_caught() {
    let mut uncaught = Vec::new();
    for canary in CANARIES {
        let caught = SEEDS
            .iter()
            .find_map(
                |&seed| match judged(seed, plan(seed), Some(canary.name)).1 {
                    Verdict::Fail(reason) => Some((seed, reason)),
                    Verdict::Pass(_) | Verdict::Inconclusive(_) => None,
                },
            )
            .or_else(|| {
                REFRESH_SEEDS.iter().find_map(|&seed| {
                    match judged(seed, refresh_plan(seed), Some(canary.name)).1 {
                        Verdict::Fail(reason) => Some((seed, reason)),
                        Verdict::Pass(_) | Verdict::Inconclusive(_) => None,
                    }
                })
            })
            .or_else(|| {
                UPLOAD_SEEDS.iter().find_map(|&seed| {
                    upload_checks(seed, Some(canary.name))
                        .err()
                        .map(|reason| (seed, reason))
                })
            })
            .or_else(|| {
                SLOW_SEEDS.iter().find_map(|&seed| {
                    slow_checks(seed, Some(canary.name))
                        .err()
                        .map(|reason| (seed, reason))
                })
            })
            .or_else(|| {
                CLOSE_SEEDS.iter().find_map(|&seed| {
                    close_checks(seed, Some(canary.name))
                        .err()
                        .map(|reason| (seed, reason))
                })
            })
            .or_else(|| {
                STORAGE_SEEDS.iter().find_map(|&seed| {
                    storage_checks(seed, Some(canary.name))
                        .err()
                        .map(|reason| (seed, reason))
                })
            })
            .or_else(|| {
                GUARD_SEEDS.iter().find_map(|&seed| {
                    guard_checks(seed, Some(canary.name))
                        .err()
                        .map(|reason| (seed, reason))
                })
            });
        match caught {
            Some((seed, reason)) => println!("canary {}: seed {seed}: {reason}", canary.name),
            None => uncaught.push(canary.name),
        }
    }
    assert!(
        uncaught.is_empty(),
        "no committed seed catches {uncaught:?}"
    );
}

#[test]
#[ignore = "arms a Tor client canary for the whole process: run alone, with --test-threads=1"]
fn the_padding_canaries_reach_a_native_seed() {
    for name in ["client-never-pads", "client-pad-ignores-traffic"] {
        anon_rpc_tor::sim::arm(Some(name));
        let caught = SEEDS
            .iter()
            .find(|&&seed| matches!(judged(seed, plan(seed), None).1, Verdict::Fail(_)));
        anon_rpc_tor::sim::arm(None);
        let seed = caught.unwrap_or_else(|| panic!("no native seed catches {name}"));
        println!("canary {name}: caught by native seed {seed}");
    }
}

type Mutation = (&'static str, fn(&mut Outcome));

const SPAN_MUTATIONS: [Mutation; 3] = [
    ("a group saw another's stream", |copy| {
        let opens: Vec<_> = copy
            .observed
            .spans
            .iter()
            .filter(|span| (span.component, span.event) == ("stream", "open"))
            .cloned()
            .collect();
        if let Some(group) = copy.observed.group_spans.first_mut() {
            group.extend(opens.iter().cloned().chain(opens.first().cloned()));
        }
    }),
    ("a group saw a client-wide span", |copy| {
        let shared = copy
            .observed
            .spans
            .iter()
            .find(|span| span.component == "channel");
        if let (Some(group), Some(span)) = (copy.observed.group_spans.first_mut(), shared) {
            group.push(span.clone());
        }
    }),
    ("a failed isolation saw a stream", |copy| {
        let opened = copy
            .observed
            .spans
            .iter()
            .find(|span| span.component == "stream");
        if let (Some(nobody), Some(span)) = (copy.observed.group_spans.last_mut(), opened) {
            nobody.push(span.clone());
        }
    }),
];

#[test]
fn the_comparator_sees_a_changed_run() {
    let seed = SEEDS
        .iter()
        .copied()
        .find(|&seed| {
            plan(seed).fault == Fault::None
                && matches!(judged(seed, plan(seed), None).1, Verdict::Pass(_))
        })
        .expect("a passing seed without faults");
    let (outcome, _) = judged(seed, plan(seed), None);
    let (other, _) = judged(seed + 1, plan(seed + 1), None);
    assert_ne!(outcome.digest, other.digest, "two seeds share a digest");
    let mut missed = Vec::new();
    let mut mutated = |name: &'static str, change: &dyn Fn(&mut Outcome)| {
        let mut copy = Outcome {
            seed: outcome.seed,
            plan: outcome.plan.clone(),
            digest: outcome.digest,
            observed: outcome.observed.clone(),
        };
        change(&mut copy);
        if !matches!(verdict(&copy), Verdict::Fail(_)) {
            missed.push(name);
        }
    };
    mutated("stall", &|copy| {
        copy.observed.stalled = Some(String::from("stalled"));
    });
    mutated("no ready event", &|copy| copy.observed.ready = 0);
    mutated("no spans", &|copy| copy.observed.spans.clear());
    for (name, change) in SPAN_MUTATIONS {
        mutated(name, &change);
    }
    mutated("an echo differs", &|copy| {
        if let Some(opened) = copy.observed.opens.values_mut().next() {
            *opened = Opened::Echoed {
                matches: false,
                len: 1,
            };
        }
    });
    mutated("an open missing", &|copy| {
        copy.observed.opens.pop_first();
    });
    mutated("a staging file left", &|copy| {
        copy.observed.files.map.insert(
            (
                anon_rpc_tor_native::Area::State,
                String::from(".guards.0.staged"),
            ),
            Vec::new(),
        );
    });
    assert!(missed.is_empty(), "the comparator missed {missed:?}");
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds, SIM_SHRINK shrinks a failure"]
fn hunt() {
    let from = env("SIM_FROM", 1_000);
    let count = env("SIM_COUNT", 64);
    let armed = armed_from_env();
    let mut tally = [0_u32; 3];
    let mut failures = Vec::new();
    for seed in from..from + count {
        let (outcome, verdict) = judged(seed, plan(seed), armed);
        println!(
            "seed {seed} {:?} {:?}: boot {} ms, done {} ms, {}",
            outcome.plan.fault,
            outcome.plan.upgrade,
            outcome.observed.boot_ms,
            outcome.observed.done_ms,
            match &verdict {
                Verdict::Pass(_) => "pass",
                Verdict::Fail(_) => "fail",
                Verdict::Inconclusive(_) => "inconclusive",
            }
        );
        match verdict {
            Verdict::Pass(_) => tally[0] += 1,
            Verdict::Inconclusive(_) => tally[2] += 1,
            Verdict::Fail(reason) => {
                tally[1] += 1;
                let plan = if std::env::var_os("SIM_SHRINK").is_some() {
                    shrink(seed, plan(seed), armed)
                } else {
                    plan(seed)
                };
                failures.push(format!("seed {seed}: {reason}\n{plan:?}"));
            }
        }
    }
    println!(
        "{count} seeds: {} pass, {} fail, {} inconclusive",
        tally[0], tally[1], tally[2]
    );
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
#[ignore = "re-picks SEEDS: the first passing seeds under SIM_COUNT that catch each canary"]
fn find_seeds() {
    let count = env("SIM_COUNT", 64);
    let mut seeds = std::collections::BTreeSet::new();
    for canary in CANARIES {
        let caught = (0..count).find(|&seed| {
            !matches!(judged(seed, plan(seed), None).1, Verdict::Fail(_))
                && matches!(
                    judged(seed, plan(seed), Some(canary.name)).1,
                    Verdict::Fail(_)
                )
        });
        let seed =
            caught.unwrap_or_else(|| panic!("no seed under {count} catches {}", canary.name));
        seeds.insert(seed);
    }
    let mut shapes = std::collections::BTreeSet::new();
    for seed in 0..count {
        let plan = plan(seed);
        let shape = format!("{:?}", std::mem::discriminant(&plan.fault));
        let onion = format!("{:?}", plan.onion);
        let fresh = [shape, onion, format!("idle {}", plan.idle)]
            .into_iter()
            .filter(|key| !shapes.contains(key))
            .collect::<Vec<_>>();
        if !fresh.is_empty() && !matches!(judged(seed, plan.clone(), None).1, Verdict::Fail(_)) {
            shapes.extend(fresh);
            seeds.insert(seed);
        }
    }
    println!(
        "const SEEDS: &[u64] = &{:?};",
        seeds.into_iter().collect::<Vec<_>>()
    );
}
