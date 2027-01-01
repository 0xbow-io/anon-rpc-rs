use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicUsize, Ordering};

use anon_rpc_tor::client::{ATTEMPT_OUTLIVED, Component, Key};
use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::sim::{CANARIES, arm};
use anon_rpc_tor_sim::client::{self, Exit, Fault, ONION_REQUEST, Outcome, Plan, Verdict, Warm};
use anon_rpc_tor_sim::compress::Encoding;
use anon_rpc_tor_sim::onion::Behavior as OnionBehavior;
use anon_rpc_tor_sim::relay::Event;
use anon_rpc_tor_sim::verdict::{Expect, expect, verdict};

const SEEDS: &[u64] = &[
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    9,
    10,
    11,
    13,
    17,
    18,
    19,
    26,
    29,
    31,
    37,
    39,
    42,
    51,
    58,
    68,
    78,
    95,
    98,
    201,
    374,
    727,
    1242,
    1769,
    2023,
    100,
    192,
    216,
    342,
    2825,
    597,
    280,
    1603,
    1147,
    272,
    7199,
    389,
    24,
    35,
    48,
    OUTAGE + 1,
    OUTAGE + 4,
    OUTAGE + 6,
    OUTAGE + 7,
    OUTAGE + 517,
    152,
    155,
    7,
    3234,
    3567,
    OUTAGE + 2722,
    OUTAGE + 3830,
    OUTAGE + 5619,
];

const OUTAGE: u64 = client::OUTAGE_SEEDS_FROM;

const LARGE_SEEDS: &[u64] = &[0, 1];

const DEAD_FALLBACK_SEEDS: &[u64] = &[0, 4];

const GUARDS_FLAP_SEEDS: &[u64] = &[0, 2, 6];

const SILENT_EXIT_SEEDS: &[u64] = &[2, 19, 27];

const TORN_APPEND_SEEDS: &[u64] = &[3, 5];

const LARGE_ONION_SEEDS: &[u64] = &[0, 1];

const CORRUPT_CONSENSUS_SEEDS: &[u64] = &[0, 1];

const SKEW_SEEDS: &[u64] = &[0, 1];

const GUARD_AGE_SEEDS: &[u64] = &[0, 1];

const GUARD_RETRY_SEEDS: &[u64] = &[0, 4];

fn guard_retry_fails(seed: u64) -> bool {
    [false, true].into_iter().any(|create| {
        let outcome = client::run_plan(seed, client::guard_retry_plan(seed, create));
        matches!(verdict(&outcome), Verdict::Fail(_))
    })
}

const NONPRIMARY_RETRY_SEEDS: &[u64] = &[8, 13];

fn nonprimary_retry_fails(seed: u64) -> bool {
    [false, true].into_iter().any(|create| {
        let outcome = client::run_plan(seed, client::nonprimary_retry_plan(seed, create));
        matches!(verdict(&outcome), Verdict::Fail(_))
    })
}

const UNLISTED_SEEDS: &[u64] = &[1, 2];
const UNLISTED_AGES_S: [u64; 2] = [client::UNLISTED_KEPT_AGE_S, client::UNLISTED_EXPIRED_AGE_S];

fn unlisted_fails(seed: u64) -> bool {
    UNLISTED_AGES_S.iter().any(|&age_s| {
        let outcome = client::run_plan(seed, client::unlisted_age_plan(seed, age_s));
        matches!(verdict(&outcome), Verdict::Fail(_))
    })
}
const GUARD_AGES_S: [u64; 2] = [client::CONFIRMED_EXPIRED_AGE_S, client::ALL_EXPIRED_AGE_S];

fn guard_age_fails(seed: u64) -> bool {
    GUARD_AGES_S.iter().any(|&age_s| {
        let outcome = client::run_plan(seed, client::guard_age_plan(seed, age_s));
        matches!(verdict(&outcome), Verdict::Fail(_))
    })
}
const SKEW_FAULTS: [Fault; 1] = [Fault::ToleratedSkew];

fn skew_fails(seed: u64) -> bool {
    SKEW_FAULTS.iter().any(|&fault| {
        let outcome = client::run_plan(seed, client::skew_plan(seed, fault));
        matches!(verdict(&outcome), Verdict::Fail(_))
    })
}

const PADDING_TIE_SEEDS: &[u64] = &[3, 13];

const PREEMPTIVE_SEEDS: &[u64] = &[0, 1, 2];

const SLOW_CLOCK_SEEDS: &[u64] = &[0, 1];
const LYING_CLOCK_SEEDS: &[u64] = &[0, 1];
const PREEMPTIVE_FAULTS: [Fault; 2] = [Fault::GuardLostAtReady, Fault::OfflineAtReady];

fn preemptive_fails(seed: u64) -> bool {
    PREEMPTIVE_FAULTS.iter().any(|&fault| {
        let outcome = client::run_plan(seed, client::preemptive_plan(seed, fault));
        matches!(verdict(&outcome), Verdict::Fail(_))
    })
}

fn env(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().expect("a number"))
}

fn client_canaries() -> impl Iterator<Item = &'static str> {
    CANARIES
        .iter()
        .map(|canary| canary.name)
        .filter(|name| name.starts_with("client-"))
}

fn fails(seed: u64) -> bool {
    matches!(verdict(&client::run(seed)), Verdict::Fail(_))
}

const ASSERTED_CANARY: &str = "client-wait-keeps-fetches";

fn caught_by_assertion(seed: u64) -> bool {
    let Err(panic) = std::panic::catch_unwind(|| client::run(seed)) else {
        return false;
    };
    let message = panic
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| panic.downcast_ref::<&str>().copied());
    if message != Some(ATTEMPT_OUTLIVED) {
        std::panic::resume_unwind(panic);
    }
    true
}

fn canary_fails(name: &str, seed: u64) -> bool {
    if name == ASSERTED_CANARY {
        return caught_by_assertion(seed);
    }
    fails(seed)
}

fn large_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::large_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn large_onion_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::large_onion_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn dead_fallbacks_fail(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::dead_fallbacks_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn guards_flap_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::guards_flap_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn silent_exit_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::silent_exit_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn slow_clock_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::slow_clock_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn lying_clock_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::lying_clock_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn torn_append_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::torn_append_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

const UPLOAD_SEEDS: &[u64] = &[1, 2];
const LEGACY_SEEDS: &[u64] = &[2, 3];

fn legacy_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::legacy_relay_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}
const CORRUPT_MD_SEEDS: &[u64] = &[0, 1];

fn corrupt_md_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::corrupt_md_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn upload_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::upload_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn the_window_check_catches_an_ignored_cwnd() {
    arm(Some("client-ignores-cwnd"));
    let verdicts: Vec<(u64, Verdict)> = UPLOAD_SEEDS
        .iter()
        .map(|&seed| {
            (
                seed,
                verdict(&client::run_plan(seed, client::upload_plan(seed))),
            )
        })
        .collect();
    arm(None);
    for (seed, verdict) in verdicts {
        let Verdict::Fail(reason) = &verdict else {
            panic!("upload seed {seed} accepts a client that ignores its window: {verdict:?}");
        };
        assert!(
            reason.contains("Vegas bound"),
            "upload seed {seed} fails for another reason: {reason}"
        );
    }
}

fn corrupt_consensus_fails(seed: u64) -> bool {
    let outcome = client::run_plan(seed, client::corrupt_consensus_plan(seed));
    matches!(verdict(&outcome), Verdict::Fail(_))
}

fn accepts_mutated(outcome: &Outcome, change: &dyn Fn(&mut Outcome)) -> bool {
    let mut copy = Outcome {
        plan: outcome.plan.clone(),
        digest: outcome.digest,
        observed: outcome.observed.clone(),
    };
    change(&mut copy);
    !matches!(verdict(&copy), Verdict::Fail(_))
}

fn timing_rejects(outcome: &Outcome) -> Vec<&'static str> {
    let mut missed = Vec::new();
    let mut mutated = |name: &'static str, change: &dyn Fn(&mut Outcome)| {
        if accepts_mutated(outcome, change) {
            missed.push(name);
        }
    };
    if outcome.observed.stalled > 0 {
        mutated("stall-open", &|copy| {
            copy.observed.stalls_open.push((0, 1));
        });
    }
    if let Some(&dropped) = outcome.observed.refresh_dropped.first() {
        mutated("rotated-guard-create", &|copy| {
            copy.observed.refresh_creates.push(dropped);
        });
        if outcome.plan.fault != client::Fault::FullDisk {
            mutated("rotated-guard-listed", &|copy| {
                copy.observed.dropped_unlisted = 0;
            });
        }
    }
    missed
}

fn comparator_rejects(outcome: &Outcome) -> Vec<&'static str> {
    let mut missed = timing_rejects(outcome);
    let mut mutated = |name: &'static str, change: &dyn Fn(&mut Outcome)| {
        if accepts_mutated(outcome, change) {
            missed.push(name);
        }
    };
    mutated("echo", &|copy| {
        if let Some(bytes) = copy.observed.echoed.values_mut().next() {
            bytes[0] ^= 1;
        }
    });
    mutated("boot-kind", &|copy| {
        copy.observed.boot_failure = Some(Kind::Internal);
    });
    mutated("isolation", &|copy| {
        let circuit = (0, 1);
        for host in ["iso1-x.sim", "iso2-x.sim"] {
            copy.observed.events.push(Event::Begin {
                circuit,
                exit: 0,
                host: String::from(host),
                flags: 1,
            });
        }
    });
    mutated("flags", &|copy| {
        copy.observed.events.push(Event::Begin {
            circuit: (9, 9),
            exit: 0,
            host: String::from("iso0-x.sim"),
            flags: 0,
        });
    });
    mutated("bootstrapped-twice", &|copy| {
        copy.observed.bootstrapped += 1;
    });
    if outcome.plan.fault == client::Fault::None {
        mutated("unlisted-guards", &|copy| {
            copy.observed.unlisted_guards = copy.observed.dropped_unlisted + 1;
        });
    }
    let strict = matches!(
        outcome.plan.fault,
        client::Fault::None | client::Fault::FullDisk
    );
    if strict && outcome.plan.onion.is_some() {
        mutated("onion-kind", &|copy| {
            copy.observed.failed.insert(ONION_REQUEST, Kind::Internal);
        });
    }
    if strict && outcome.plan.onion == Some(OnionBehavior::Honest) {
        mutated("onion-span", &|copy| {
            copy.observed
                .spans
                .retain(|span| span.component != Component::Onion || span.event != "intro");
        });
    }
    missed
}

#[test]
fn state_plans_pass() {
    on_every_core(GUARD_RETRY_SEEDS, |&seed| {
        for create in [false, true] {
            let outcome = client::run_plan(seed, client::guard_retry_plan(seed, create));
            let Verdict::Pass(_) = verdict(&outcome) else {
                panic!(
                    "guard retry seed {seed} create {create}: {:?}",
                    verdict(&outcome)
                );
            };
        }
    });
    on_every_core(GUARD_AGE_SEEDS, |&seed| {
        for age_s in GUARD_AGES_S {
            let outcome = client::run_plan(seed, client::guard_age_plan(seed, age_s));
            let Verdict::Pass(_) = verdict(&outcome) else {
                panic!("guard age seed {seed} {age_s} s: {:?}", verdict(&outcome));
            };
        }
    });
    on_every_core(SKEW_SEEDS, |&seed| {
        for fault in SKEW_FAULTS {
            let outcome = client::run_plan(seed, client::skew_plan(seed, fault));
            let Verdict::Pass(_) = verdict(&outcome) else {
                panic!("skew seed {seed} {fault:?}: {:?}", verdict(&outcome));
            };
        }
    });
    on_every_core(CORRUPT_CONSENSUS_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::corrupt_consensus_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("corrupt consensus seed {seed}: {:?}", verdict(&outcome));
        };
    });
    on_every_core(CORRUPT_MD_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::corrupt_md_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!(
                "corrupt microdescriptor seed {seed}: {:?}",
                verdict(&outcome)
            );
        };
    });
    on_every_core(NONPRIMARY_RETRY_SEEDS, |&seed| {
        for create in [false, true] {
            let outcome = client::run_plan(seed, client::nonprimary_retry_plan(seed, create));
            let Verdict::Pass(_) = verdict(&outcome) else {
                panic!(
                    "non-primary retry seed {seed} create {create}: {:?}",
                    verdict(&outcome)
                );
            };
        }
    });
    on_every_core(UNLISTED_SEEDS, |&seed| {
        for age_s in UNLISTED_AGES_S {
            let outcome = client::run_plan(seed, client::unlisted_age_plan(seed, age_s));
            let Verdict::Pass(_) = verdict(&outcome) else {
                panic!(
                    "unlisted guard seed {seed} {age_s} s: {:?}",
                    verdict(&outcome)
                );
            };
        }
    });
    on_every_core(LEGACY_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::legacy_relay_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("legacy relay seed {seed}: {:?}", verdict(&outcome));
        };
    });
    on_every_core(UPLOAD_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::upload_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("upload seed {seed}: {:?}", verdict(&outcome));
        };
    });
}

#[test]
fn special_worlds_pass() {
    on_every_core(LARGE_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::large_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("large directory seed {seed}: {:?}", verdict(&outcome));
        };
    });
    on_every_core(DEAD_FALLBACK_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::dead_fallbacks_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("dead fallbacks seed {seed}: {:?}", verdict(&outcome));
        };
    });
    on_every_core(GUARDS_FLAP_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::guards_flap_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("guards flap seed {seed}: {:?}", verdict(&outcome));
        };
    });
    on_every_core(SILENT_EXIT_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::silent_exit_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("silent exit seed {seed}: {:?}", verdict(&outcome));
        };
    });
    on_every_core(TORN_APPEND_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::torn_append_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("torn append seed {seed}: {:?}", verdict(&outcome));
        };
    });
    on_every_core(LARGE_ONION_SEEDS, |&seed| {
        let outcome = client::run_plan(seed, client::large_onion_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("large onion seed {seed}: {:?}", verdict(&outcome));
        };
    });
    on_every_core(PADDING_TIE_SEEDS, |&seed| {
        let outcome = slower_than_history(seed, LATE_FASTEST_MS, RESET_KEYS);
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("padding tie seed {seed}: {:?}", verdict(&outcome));
        };
    });
}

#[test]
fn a_clock_days_slow_stops_bootstrap_with_clock_skew() {
    for &seed in SLOW_CLOCK_SEEDS {
        let outcome = client::run_plan(seed, client::slow_clock_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("slow clock seed {seed}: {:?}", verdict(&outcome));
        };
    }
}

#[test]
fn one_relay_that_lies_about_the_clock_does_not_stop_bootstrap() {
    for &seed in LYING_CLOCK_SEEDS {
        let outcome = client::run_plan(seed, client::lying_clock_plan(seed));
        let Verdict::Pass(_) = verdict(&outcome) else {
            panic!("lying clock seed {seed}: {:?}", verdict(&outcome));
        };
    }
}

#[test]
fn committed_client_seeds_hold_replay_and_catch_every_canary() {
    on_every_core(SEEDS, |&seed| {
        let first = client::run(seed);
        let Verdict::Pass(digest) = verdict(&first) else {
            panic!("seed {seed} {:?}: {:?}", first.plan.fault, verdict(&first));
        };
        let again = client::run(seed);
        assert_eq!(
            Verdict::Pass(digest),
            verdict(&again),
            "seed {seed} replayed differently"
        );
        let opens = !matches!(
            expect(first.plan.fault),
            Expect::BootFails(_) | Expect::Waits(_) | Expect::Outage(_)
        );
        if !first.plan.opens.is_empty() && opens {
            let missed = comparator_rejects(&first);
            assert!(missed.is_empty(), "the verdict accepts mutated {missed:?}");
        }
    });
    arm(Some("client-isolation-ignored"));
    let crossed = BURST_SEEDS.iter().all(|&seed| {
        matches!(
            verdict(&client::run_plan(seed, client::burst_plan(seed))),
            Verdict::Fail(_)
        )
    }) && CBT_SEEDS.iter().all(|&seed| {
        let outcome = slower_than_history(seed, LATE_FASTEST_MS, RESET_KEYS);
        matches!(verdict(&outcome), Verdict::Fail(_))
    });
    arm(None);
    assert!(
        crossed,
        "a burst seed accepts streams of two keys on one circuit"
    );
    the_window_check_catches_an_ignored_cwnd();
    let names: Vec<&str> = client_canaries().collect();
    let uncaught: Vec<&str> = on_every_core(&names, |&name| uncaught(name))
        .into_iter()
        .flatten()
        .collect();
    assert!(
        uncaught.is_empty(),
        "no committed seed catches {uncaught:?}"
    );
}

fn uncaught(name: &str) -> Option<&str> {
    arm(Some(name));
    let caught = catching(name);
    arm(None);
    let Some(Catch { world, seed }) = caught else {
        return Some(name);
    };
    println!("canary {name}: caught by {world} seed {seed}");
    None
}

fn on_every_core<T: Sync, R: Send>(items: &[T], map: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(1, NonZeroUsize::get);
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                scope.spawn(|| {
                    let mut mapped = Vec::new();
                    while let Some(item) = items.get(next.fetch_add(1, Ordering::Relaxed)) {
                        mapped.push(map(item));
                    }
                    mapped
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| worker.join().expect("no run panics"))
            .collect()
    })
}

struct World {
    name: &'static str,
    seeds: &'static [u64],
    fails: fn(u64) -> bool,
}

impl World {
    fn catch(&self) -> Option<Catch> {
        let seed = self
            .seeds
            .iter()
            .copied()
            .find(|&seed| (self.fails)(seed))?;
        Some(Catch {
            world: self.name,
            seed,
        })
    }
}

struct Catch {
    world: &'static str,
    seed: u64,
}

const WORLDS: &[World] = &[
    World {
        name: "large",
        seeds: LARGE_SEEDS,
        fails: large_fails,
    },
    World {
        name: "large-onion",
        seeds: LARGE_ONION_SEEDS,
        fails: large_onion_fails,
    },
    World {
        name: "dead-fallbacks",
        seeds: DEAD_FALLBACK_SEEDS,
        fails: dead_fallbacks_fail,
    },
    World {
        name: "guards-flap",
        seeds: GUARDS_FLAP_SEEDS,
        fails: guards_flap_fails,
    },
    World {
        name: "silent-exit",
        seeds: SILENT_EXIT_SEEDS,
        fails: silent_exit_fails,
    },
    World {
        name: "torn-append",
        seeds: TORN_APPEND_SEEDS,
        fails: torn_append_fails,
    },
    World {
        name: "cbt",
        seeds: CBT_SEEDS,
        fails: cbt_fails,
    },
    World {
        name: "skew",
        seeds: SKEW_SEEDS,
        fails: skew_fails,
    },
    World {
        name: "slow-clock",
        seeds: SLOW_CLOCK_SEEDS,
        fails: slow_clock_fails,
    },
    World {
        name: "lying-clock",
        seeds: LYING_CLOCK_SEEDS,
        fails: lying_clock_fails,
    },
    World {
        name: "guard-age",
        seeds: GUARD_AGE_SEEDS,
        fails: guard_age_fails,
    },
    World {
        name: "guard-retry",
        seeds: GUARD_RETRY_SEEDS,
        fails: guard_retry_fails,
    },
    World {
        name: "corrupt-consensus",
        seeds: CORRUPT_CONSENSUS_SEEDS,
        fails: corrupt_consensus_fails,
    },
    World {
        name: "upload",
        seeds: UPLOAD_SEEDS,
        fails: upload_fails,
    },
    World {
        name: "nonprimary-retry",
        seeds: NONPRIMARY_RETRY_SEEDS,
        fails: nonprimary_retry_fails,
    },
    World {
        name: "unlisted",
        seeds: UNLISTED_SEEDS,
        fails: unlisted_fails,
    },
    World {
        name: "legacy",
        seeds: LEGACY_SEEDS,
        fails: legacy_fails,
    },
    World {
        name: "corrupt-md",
        seeds: CORRUPT_MD_SEEDS,
        fails: corrupt_md_fails,
    },
    World {
        name: "slower",
        seeds: SLOWER_WORLD_SEEDS,
        fails: slower_world_fails,
    },
    World {
        name: "kill",
        seeds: KILL_SEEDS,
        fails: |seed| kill_check(seed).is_err(),
    },
    World {
        name: "preemptive",
        seeds: PREEMPTIVE_SEEDS,
        fails: preemptive_fails,
    },
    World {
        name: "refusing",
        seeds: REFUSING_SEEDS,
        fails: |seed| refusal_check(seed).is_err(),
    },
    World {
        name: "many-keys",
        seeds: MANY_KEYS_SEEDS,
        fails: |seed| many_keys_check(seed).is_err(),
    },
    World {
        name: "lost-tunnel",
        seeds: LOST_TUNNEL_SEEDS,
        fails: |seed| lost_tunnels_check(seed).is_err(),
    },
    World {
        name: "throttled",
        seeds: THROTTLED_SEEDS,
        fails: |seed| throttled_check(seed).is_err(),
    },
    World {
        name: "backlog",
        seeds: BACKLOG_SEEDS,
        fails: |seed| backlog_check(seed).is_err(),
    },
    World {
        name: "hang-up",
        seeds: HANG_UP_SEEDS,
        fails: |seed| hang_up_check(seed).is_err(),
    },
];

const CAUGHT_IN: &[(&str, &str)] = &[
    ("client-appends-after-torn-tail", "torn-append"),
    ("client-bad-stored-consensus-blocks", "guard-age"),
    ("client-cbt-hop-time", "cbt"),
    ("client-cbt-ignores-history", "cbt"),
    ("client-cbt-never-resets", "cbt"),
    ("client-cbt-resets-early", "cbt"),
    ("client-cbt-unreadable-blocks", "cbt"),
    ("client-create-failure-spares-guard", "guard-retry"),
    ("client-exit-refusal-unnamed", "refusing"),
    ("client-fetch-request-skips-window", "large"),
    ("client-full-table-refuses-opens", "many-keys"),
    ("client-guard-retry-without-delay", "guards-flap"),
    ("client-guards-down-fails-open", "guards-flap"),
    ("client-guards-never-expire", "guard-age"),
    ("client-guards-wait-a-minute", "kill"),
    ("client-ignores-relay-protocols", "legacy"),
    ("client-keeps-torn-microdescriptor", "torn-append"),
    ("client-lane-ignores-build", "dead-fallbacks"),
    ("client-late-circuit-dropped", "cbt"),
    (
        "client-nonprimary-retry-at-primary-floor",
        "nonprimary-retry",
    ),
    ("client-preemptive-waits-for-the-look", "preemptive"),
    ("client-relaunch-without-wait", "cbt"),
    ("client-skew-blocks-on-one-relay", "lying-clock"),
    ("client-slow-clock-waits-for-certs", "slow-clock"),
    ("client-stale-retry-kept", "throttled"),
    ("client-stream-waits-one-circuit", "silent-exit"),
    ("client-unconfirmed-guards-expire-early", "guard-age"),
    ("client-unlisted-guards-never-expire", "unlisted"),
    ("client-unreached-fallback-spends-attempt", "guards-flap"),
    ("client-unreached-guard-spends-attempt", "guards-flap"),
    ("client-unsent-begin-drops-open", "lost-tunnel"),
];

fn worlds_catch() -> bool {
    WORLDS.iter().any(|world| world.catch().is_some())
}

fn catching(name: &str) -> Option<Catch> {
    let hinted = CAUGHT_IN
        .iter()
        .find(|(canary, _)| *canary == name)
        .and_then(|(_, hint)| WORLDS.iter().find(|world| world.name == *hint))
        .and_then(World::catch);
    hinted
        .or_else(|| {
            let seed = SEEDS
                .iter()
                .copied()
                .find(|&seed| canary_fails(name, seed))?;
            Some(Catch {
                world: "random",
                seed,
            })
        })
        .or_else(|| WORLDS.iter().find_map(World::catch))
}

fn shrink(seed: u64, mut plan: Plan) -> Plan {
    let still_fails = |plan: &Plan| {
        matches!(
            verdict(&client::run_plan(seed, plan.clone())),
            Verdict::Fail(_)
        )
    };
    let mut candidates: Vec<Plan> = Vec::new();
    // Bound: each pass keeps one smaller plan or stops, and plans are finite.
    loop {
        candidates.clear();
        for index in 0..plan.opens.len() {
            let mut smaller = plan.clone();
            smaller.opens.remove(index);
            candidates.push(smaller);
        }
        if plan.warm != Warm::Cold {
            candidates.push(Plan {
                warm: Warm::Cold,
                ..plan.clone()
            });
        }
        if plan.refresh {
            candidates.push(Plan {
                refresh: false,
                ..plan.clone()
            });
        }
        if plan.rotate_guards {
            candidates.push(Plan {
                rotate_guards: false,
                ..plan.clone()
            });
        }
        if plan.onion.is_some() {
            candidates.push(Plan {
                onion: None,
                ..plan.clone()
            });
        }
        if plan
            .encodings
            .iter()
            .any(|encoding| *encoding != Encoding::Identity)
        {
            let encodings = vec![Encoding::Identity; plan.encodings.len()];
            candidates.push(Plan {
                encodings,
                ..plan.clone()
            });
        }
        for (index, open) in plan.opens.iter().enumerate() {
            if open.payload_len > 1 {
                let mut smaller = plan.clone();
                smaller.opens[index].payload_len = open.payload_len / 2;
                candidates.push(smaller);
            }
        }
        let Some(smaller) = candidates.iter().find(|candidate| still_fails(candidate)) else {
            return plan;
        };
        plan = smaller.clone();
    }
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds, and as many outage seeds, SIM_ARM arms a canary, SIM_SHRINK shrinks failures, SIM_TRACE prints them"]
fn client_hunt() {
    let from = env("SIM_FROM", 0);
    let count = env("SIM_COUNT", 256);
    let armed = std::env::var("SIM_ARM").ok();
    arm(armed.as_deref());
    let mut failures = Vec::new();
    let mut inconclusive = 0u32;
    let seeds = (from..from + count).chain(OUTAGE + from..OUTAGE + from + count);
    for seed in seeds {
        let outcome = client::run(seed);
        match verdict(&outcome) {
            Verdict::Pass(_) => {}
            Verdict::Inconclusive(reason) => {
                inconclusive += 1;
                println!("inconclusive seed {seed}: {reason}");
            }
            Verdict::Fail(reason) => {
                let plan = if std::env::var_os("SIM_SHRINK").is_some() {
                    shrink(seed, outcome.plan)
                } else {
                    outcome.plan
                };
                failures.push(format!("seed {seed}: {reason}; plan {plan:?}"));
            }
        }
    }
    let count = 2 * count;
    println!(
        "{count} seeds: {} passed, {} failed, {inconclusive} inconclusive",
        count - u64::try_from(failures.len()).expect("few") - u64::from(inconclusive),
        failures.len()
    );
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
#[ignore = "re-picks SEEDS: under SIM_COUNT, the first seed that catches each client canary and the first that passes each fault"]
fn find_client_seeds() {
    let count = env("SIM_COUNT", 256);
    let mut seeds = std::collections::BTreeSet::new();
    for name in client_canaries() {
        arm(Some(name));
        let large = worlds_catch();
        let caught = (0..count).find(|&seed| !large && fails(seed));
        arm(None);
        if large {
            continue;
        }
        let seed = caught.unwrap_or_else(|| panic!("no seed under {count} catches {name}"));
        assert!(
            matches!(verdict(&client::run(seed)), Verdict::Pass(_)),
            "seed {seed} fails unarmed"
        );
        seeds.insert(seed);
    }
    let mut faults = std::collections::BTreeSet::new();
    for seed in 0..count {
        let outcome = client::run(seed);
        let fault = std::mem::discriminant(&outcome.plan.fault);
        let new = !faults.iter().any(|known| *known == format!("{fault:?}"));
        if new && matches!(verdict(&outcome), Verdict::Pass(_)) {
            faults.insert(format!("{fault:?}"));
            seeds.insert(seed);
        }
    }
    let mut behaviors = std::collections::BTreeSet::new();
    for seed in 0..count {
        let outcome = client::run(seed);
        let Some(behavior) = outcome.plan.onion else {
            continue;
        };
        let strict = matches!(outcome.plan.fault, client::Fault::None);
        if strict
            && behaviors.insert(format!("{behavior:?}"))
            && matches!(verdict(&outcome), Verdict::Pass(_))
        {
            seeds.insert(seed);
        }
    }
    println!(
        "const SEEDS: &[u64] = &{:?};",
        seeds.into_iter().collect::<Vec<_>>()
    );
}

#[test]
#[ignore = "lists the silent-exit verdicts of the first SIM_COUNT seeds"]
fn silent_exit_verdicts() {
    for seed in 0..env("SIM_COUNT", 16) {
        let outcome = client::run_plan(seed, client::silent_exit_plan(seed));
        println!(
            "seed {seed} {:?}: {:?}",
            outcome.plan.fault,
            verdict(&outcome)
        );
    }
}

#[test]
#[ignore = "a profile: SIM_COUNT fault-free seeds, time split by component"]
fn client_profile() {
    let count = env("SIM_COUNT", 64);
    let mut sim_ms: std::collections::BTreeMap<String, (u64, u64)> =
        std::collections::BTreeMap::new();
    let mut cpu_ns: std::collections::BTreeMap<&str, u128> = std::collections::BTreeMap::new();
    let mut runs = 0u64;
    for seed in 0..count {
        let mut plan = client::plan(seed);
        plan.fault = client::Fault::None;
        plan.warm = Warm::Cold;
        let outcome = client::run_plan(seed, plan);
        if !matches!(verdict(&outcome), Verdict::Pass(_)) {
            continue;
        }
        runs += 1;
        let first_open = outcome
            .observed
            .spans
            .iter()
            .find(|span| span.event == "open" && format!("{:?}", span.component) == "Stream");
        for span in outcome
            .observed
            .spans
            .iter()
            .filter(|span| span.elapsed_ms > 0)
            .chain(first_open)
        {
            let entry = sim_ms
                .entry(format!("{:?}/{}", span.component, span.event))
                .or_default();
            entry.0 += span.elapsed_ms;
            entry.1 += 1;
        }
        for (kind, ns) in &outcome.observed.cpu_ns {
            *cpu_ns.entry(kind).or_default() += ns;
        }
    }
    println!("{runs} fault-free runs; simulated time per span (mean ms, count):");
    for (name, (total, n)) in &sim_ms {
        println!("  {name:<32} {:>8} ms  x{n}", total / n);
    }
    println!("client CPU per run by input (mean us):");
    for (kind, ns) in &cpu_ns {
        println!("  {kind:<12} {:>10}", ns / u128::from(runs.max(1)) / 1_000);
    }
}

type MakePlan = fn(u64) -> Plan;

fn span_count(outcome: &Outcome, component: Component, event: &str) -> usize {
    outcome
        .observed
        .spans
        .iter()
        .filter(|span| span.component == component && span.event == event)
        .count()
}

#[test]
#[ignore = "lists the burst plans' verdicts and counts for the first SIM_COUNT seeds"]
fn burst_profile() {
    let count = env("SIM_COUNT", 32);
    let plans: [(&str, MakePlan); 3] = [
        ("burst", client::burst_plan),
        ("silent-exit", client::silent_exit_burst_plan),
        ("silent-relay", client::silent_relay_burst_plan),
    ];
    for (name, make) in plans {
        for seed in 0..count {
            let outcome = client::run_plan(seed, make(seed));
            println!(
                "{name} {seed} {:?}: launches {}, exit-timeouts {}, closed {}, {:?}",
                outcome.plan.fault,
                span_count(&outcome, Component::Circuit, "launch"),
                span_count(&outcome, Component::Stream, "exit-timeout"),
                span_count(&outcome, Component::Circuit, "closed"),
                verdict(&outcome)
            );
        }
    }
}

const BURST_SEEDS: &[u64] = &[0, 5];

const SILENT_EXIT_BURST_SEEDS: &[u64] = &[0, 3];

const SILENT_RELAY_BURST_SEEDS: &[u64] = &[0, 3];

const FULL_CIRCUIT_SEEDS: &[u64] = &[0];

const BURST_LAUNCHES_MAX: usize = 16;

const BEGINS_SPREAD_MS_MAX: u64 = 1_000;

fn burst_outcome(name: &str, seed: u64, make: MakePlan, retries: bool) -> Outcome {
    let outcome = client::run_plan(seed, make(seed));
    let again = client::run_plan(seed, make(seed));
    assert_eq!(outcome.digest, again.digest, "{name} seed {seed} replays");
    let Verdict::Pass(_) = verdict(&outcome) else {
        panic!("{name} seed {seed}: {:?}", verdict(&outcome));
    };
    let launches = span_count(&outcome, Component::Circuit, "launch");
    let begins: Vec<u64> = outcome
        .observed
        .spans
        .iter()
        .filter(|span| span.component == Component::Stream && span.event == "begin")
        .map(|span| span.at_ms)
        .collect();
    let spread_ms = begins
        .iter()
        .max()
        .zip(begins.iter().min())
        .map_or(0, |(last, first)| last - first);
    println!("{name} seed {seed}: {launches} launches, begins spread {spread_ms} ms");
    assert!(
        retries || spread_ms <= BEGINS_SPREAD_MS_MAX,
        "{name} seed {seed}: the first and last streams began {spread_ms} ms apart"
    );
    assert!(
        launches <= BURST_LAUNCHES_MAX,
        "{name} seed {seed}: {launches} circuits launched for {} keys",
        client::BURST_KEYS
    );
    outcome
}

#[test]
fn queued_opens_share_a_building_circuit_and_survive_its_loss() {
    for &seed in BURST_SEEDS {
        burst_outcome("burst", seed, client::burst_plan, false);
    }
    for &seed in FULL_CIRCUIT_SEEDS {
        let outcome = burst_outcome("full circuit", seed, client::full_circuit_plan, false);
        assert_eq!(outcome.observed.echoed.len(), client::FULL_CIRCUIT_OPENS);
    }
    for &seed in SILENT_EXIT_BURST_SEEDS {
        let outcome = burst_outcome("silent exit", seed, client::silent_exit_burst_plan, true);
        let retried = span_count(&outcome, Component::Stream, "exit-timeout");
        assert!(retried > 0, "silent exit seed {seed}: no stream retried");
    }
    for &seed in SILENT_RELAY_BURST_SEEDS {
        let outcome = burst_outcome("silent relay", seed, client::silent_relay_burst_plan, false);
        let closed = span_count(&outcome, Component::Circuit, "closed");
        assert!(
            closed > 0,
            "silent relay seed {seed}: no shared circuit failed"
        );
    }
}

const BACKLOG_SEEDS: &[u64] = &[0, 1, 2, 3];

fn backlog_check(seed: u64) -> Result<(), String> {
    let outcome = client::run_plan(seed, client::backlog_plan(seed));
    let observed = &outcome.observed;
    let wait = observed
        .join_answered_ms
        .zip(observed.joined_ms)
        .map(|(answered_ms, joined_ms)| answered_ms - joined_ms);
    println!("backlog seed {seed}: the joining stream's first byte took {wait:?} ms");
    if wait.is_none() {
        return Err(format!(
            "backlog seed {seed}: no stream joined the backlog and got an answer"
        ));
    }
    passes("backlog", seed, &outcome)
}

#[test]
fn a_stream_that_joins_a_backlog_waits_one_turn() {
    let failures: Vec<String> = BACKLOG_SEEDS
        .iter()
        .filter_map(|&seed| backlog_check(seed).err())
        .collect();
    assert!(failures.is_empty(), "{failures:#?}");
}

const HANG_UP_SEEDS: &[u64] = &[0, 1, 2];

fn hang_up_check(seed: u64) -> Result<(), String> {
    let outcome = client::run_plan(seed, client::guard_hangs_up_plan(seed));
    let observed = &outcome.observed;
    let cut = observed
        .opened
        .values()
        .filter(|stream| observed.ended.contains_key(&stream.0))
        .count();
    let clean = observed
        .ended
        .values()
        .filter(|kind| kind.is_none())
        .count();
    println!(
        "hang-up seed {seed}: {} opened, {cut} cut by the hang-up, {clean} ended clean",
        observed.opened.len()
    );
    if cut == 0 {
        return Err(format!(
            "hang-up seed {seed}: no stream was open at the hang-up"
        ));
    }
    if clean != 0 {
        return Err(format!(
            "hang-up seed {seed}: a lost link read as a clean end"
        ));
    }
    Ok(())
}

#[test]
fn a_guard_that_hangs_up_resets_every_open_stream_with_a_kind() {
    for &seed in HANG_UP_SEEDS {
        hang_up_check(seed).unwrap_or_else(|failure| panic!("{failure}"));
    }
}

const CBT_SEEDS: &[u64] = &[0, 1, 15];

const LEARNED_RESET_SEEDS: &[u64] = &[3, 13];

const STORED_TIMES: usize = 200;

const LEARNED_OVER_DIVISOR: usize = 3;

const STORED_SPREAD: usize = 10;

const UNREADABLE_HISTORIES: &[&[u8]] =
    &[b"anon-rpc-tor-cbt 9\nt 40\n", b"anon-rpc-tor-cbt 1\nt x\n"];

const RESET_FASTEST_MS: u32 = 35;

const RESET_KEYS: u64 = 4;

const LATE_FASTEST_MS: u32 = 60;

const LATE_KEYS: &[u64] = &[4, 8];

const LATE_SEEDS: &[u64] = &[15];

const SLOWER_SEEDS: &[(u64, u64)] = &[(7, 4), (26, 8)];
const SLOWER_WORLD_SEEDS: &[u64] = &[7, 26];

fn slower_world_fails(seed: u64) -> bool {
    SLOWER_SEEDS
        .iter()
        .any(|&(paired, keys)| paired == seed && slower_fails(seed, keys))
}

fn whole_builds_ms(outcome: &Outcome) -> Vec<u64> {
    let mut builds: Vec<u64> = outcome
        .observed
        .spans
        .iter()
        .filter_map(|span| span.detail.strip_prefix("build ")?.parse().ok())
        .collect();
    builds.sort_unstable();
    builds
}

fn fast_history(fastest_ms: u32) -> Vec<u8> {
    let times: Vec<u32> = (0..STORED_TIMES)
        .map(|index| fastest_ms + u32::try_from(index % STORED_SPREAD).expect("small"))
        .collect();
    client::stored_history(&times)
}

fn passes(name: &str, seed: u64, outcome: &Outcome) -> Result<(), String> {
    match verdict(outcome) {
        Verdict::Pass(_) => Ok(()),
        other => Err(format!("{name} seed {seed}: {other:?}")),
    }
}

fn learned_check(seed: u64) -> Result<(), String> {
    let outcome = client::run_plan(seed, client::learned_plan(seed));
    passes("learned", seed, &outcome)?;
    let builds = whole_builds_ms(&outcome);
    let close = outcome.observed.learned_close_ms;
    let over = close.map(|close_ms| builds.iter().filter(|&&ms| ms > close_ms).count());
    println!(
        "learned seed {seed}: {} builds, {over:?} over close {close:?}, median {:?}",
        builds.len(),
        builds.get(builds.len() / 2)
    );
    let resets = span_count(&outcome, Component::Circuit, "timeouts-reset");
    match over {
        None if resets > 0 => Ok(()),
        Some(over) if over * LEARNED_OVER_DIVISOR <= builds.len() => Ok(()),
        _ => Err(format!(
            "learned seed {seed}: close {close:?} leaves {over:?} of {} builds over it",
            builds.len()
        )),
    }
}

const MANY_KEYS_SEEDS: &[u64] = &[0, 2];

fn many_keys_check(seed: u64) -> Result<(), String> {
    let outcome = client::run_plan(seed, client::many_keys_plan(seed));
    println!(
        "many keys seed {seed}: {} opens failed, {} spent circuits",
        outcome.observed.failed.len(),
        outcome.observed.spent_circuits
    );
    passes("many keys", seed, &outcome)
}

#[test]
fn more_keys_than_circuits_are_all_served() {
    for &seed in MANY_KEYS_SEEDS {
        if let Err(message) = many_keys_check(seed) {
            panic!("{message}");
        }
    }
}

fn refused_check(seed: u64) -> Result<(), String> {
    let outcome = client::run_plan(seed, client::extends_refused_plan(seed));
    passes("extends refused", seed, &outcome)
}

fn slower_than_history(seed: u64, fastest_ms: u32, keys: u64) -> Outcome {
    let stored = fast_history(fastest_ms);
    let plan = client::stored_history_plan(seed, stored, keys, client::Fault::SlowerThanHistory);
    client::run_plan(seed, plan)
}

fn later_open_check(name: &str, seed: u64, outcome: &Outcome) -> Result<(), String> {
    let later = u64::try_from(outcome.plan.opens.len()).expect("few opens");
    match outcome.observed.failed.get(&later) {
        Some(kind) => Err(format!(
            "{name} seed {seed}: the later open failed {kind:?}"
        )),
        None => Ok(()),
    }
}

fn reset_check(seed: u64) -> Result<(), String> {
    let outcome = slower_than_history(seed, RESET_FASTEST_MS, RESET_KEYS);
    passes("reset", seed, &outcome)?;
    let resets = span_count(&outcome, Component::Circuit, "timeouts-reset");
    let failed = outcome.observed.failed.len();
    println!("reset seed {seed}: {resets} resets, {failed} opens timed out");
    if resets == 0 {
        return Err(format!(
            "reset seed {seed}: a run of timeouts never reset the estimate"
        ));
    }
    later_open_check("reset", seed, &outcome)
}

fn late_check(seed: u64) -> Result<(), String> {
    let mut late_built = 0;
    for &keys in LATE_KEYS {
        let outcome = slower_than_history(seed, LATE_FASTEST_MS, keys);
        passes("late", seed, &outcome)?;
        late_built += outcome
            .observed
            .spans
            .iter()
            .filter(|span| span.event == "built" && span.detail == "late")
            .count();
    }
    println!("late seed {seed}: {late_built} late builds finished");
    if late_built == 0 && LATE_SEEDS.contains(&seed) {
        return Err(format!(
            "late seed {seed}: no build finished after its close limit"
        ));
    }
    Ok(())
}

fn unreadable_history_check(seed: u64) -> Result<(), String> {
    for bytes in UNREADABLE_HISTORIES {
        let plan =
            client::stored_history_plan(seed, bytes.to_vec(), RESET_KEYS, client::Fault::None);
        let outcome = client::run_plan(seed, plan);
        passes("unreadable history", seed, &outcome)?;
        let late = span_count(&outcome, Component::Circuit, "late");
        if late > 0 {
            return Err(format!(
                "unreadable history seed {seed}: {late} circuits outlived a discarded history"
            ));
        }
    }
    Ok(())
}

fn cbt_check(seed: u64) -> Result<(), String> {
    learned_check(seed)?;
    refused_check(seed)?;
    reset_check(seed)?;
    late_check(seed)?;
    unreadable_history_check(seed)
}

fn cbt_fails(seed: u64) -> bool {
    CBT_SEEDS.contains(&seed) && cbt_check(seed).is_err()
}

fn slower_check(seed: u64, keys: u64) -> Result<(), String> {
    let outcome = slower_than_history(seed, LATE_FASTEST_MS, keys);
    passes("slower", seed, &outcome)?;
    let restarts = span_count(&outcome, Component::Boot, "restart-wait");
    let resets = span_count(&outcome, Component::Circuit, "timeouts-reset");
    println!("slower seed {seed} keys {keys}: {restarts} restarts, {resets} resets");
    if restarts == 0 {
        return Err(format!(
            "slower seed {seed}: every fallback answered before its one-hop deadline"
        ));
    }
    Ok(())
}

fn slower_fails(seed: u64, keys: u64) -> bool {
    slower_check(seed, keys).is_err()
}

#[test]
#[ignore = "a hunt of the world slower than its history: SIM_FROM and SIM_COUNT pick the seeds, each run with every LATE_KEYS count"]
fn slower_hunt() {
    let from = env("SIM_FROM", 0);
    let count = env("SIM_COUNT", 128);
    let mut failures = Vec::new();
    let (mut restarts, mut resets) = (0usize, 0usize);
    for seed in from..from + count {
        for &keys in LATE_KEYS {
            let outcome = slower_than_history(seed, LATE_FASTEST_MS, keys);
            restarts += span_count(&outcome, Component::Boot, "restart-wait");
            resets += span_count(&outcome, Component::Circuit, "timeouts-reset");
            if let Err(message) = passes("slower", seed, &outcome) {
                failures.push(format!("{message} with {keys} keys"));
            }
        }
    }
    println!(
        "{count} slower seeds: {} failed, {restarts} restarts, {resets} resets",
        failures.len()
    );
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn timed_out_fallbacks_start_the_bootstrap_again() {
    for &(seed, keys) in SLOWER_SEEDS {
        if let Err(message) = slower_check(seed, keys) {
            panic!("{message}");
        }
    }
}

#[test]
fn build_timeouts_follow_whole_builds() {
    for &seed in CBT_SEEDS {
        if let Err(message) = cbt_check(seed) {
            panic!("{message}");
        }
    }
    for &seed in LEARNED_RESET_SEEDS {
        if let Err(message) = learned_check(seed) {
            panic!("{message}");
        }
    }
}

const KILL_SEEDS: &[u64] = &[0, 1, 2];

const KILL_IDLE_MS_MIN: u64 = 5_000;

const KILL_IDLE_SPREAD_MS: u64 = 25_000;

const KILL_SAMPLES_LOST_MAX: usize = 32;

fn samples(outcome: &Outcome) -> usize {
    outcome.observed.stored.get(&Key::Cbt).map_or(0, |bytes| {
        bytes
            .split(|byte| *byte == b'\n')
            .filter(|line| line.starts_with(b"t "))
            .count()
    })
}

fn kill_check(seed: u64) -> Result<(), String> {
    let idle_ms = KILL_IDLE_MS_MIN + seed.wrapping_mul(7_919) % KILL_IDLE_SPREAD_MS;
    let closed_plan = Plan {
        idle_ms,
        ..client::burst_plan(seed)
    };
    let killed_plan = Plan {
        exit: Exit::Kill,
        ..closed_plan.clone()
    };
    let closed = client::run_plan(seed, closed_plan);
    passes("closed", seed, &closed)?;
    let killed = client::run_plan(seed, killed_plan);
    let guards = |outcome: &Outcome| outcome.observed.stored.get(&Key::Guards).cloned();
    if guards(&killed) != guards(&closed) {
        return Err(format!(
            "kill seed {seed}: the guards on disk {idle_ms} ms after the last open differ from a clean close"
        ));
    }
    let lost = samples(&closed).saturating_sub(samples(&killed));
    println!(
        "kill seed {seed}: idle {idle_ms} ms, {lost} samples lost of {}",
        samples(&closed)
    );
    if lost > KILL_SAMPLES_LOST_MAX {
        return Err(format!("kill seed {seed}: {lost} build times lost"));
    }
    Ok(())
}

#[test]
fn a_killed_client_keeps_its_guards_and_most_build_times() {
    for &seed in KILL_SEEDS {
        if let Err(message) = kill_check(seed) {
            panic!("{message}");
        }
    }
}

const REFUSING_SEEDS: &[u64] = &[0, 1];

fn refusal_check(seed: u64) -> Result<(), String> {
    let plan = Plan {
        fault: client::Fault::RefusingExits,
        onion: None,
        ..client::plan(seed)
    };
    let outcome = client::run_plan(seed, plan);
    let observed = &outcome.observed;
    let kinds: Vec<Option<Kind>> = observed
        .failed
        .values()
        .map(|kind| Some(*kind))
        .chain(observed.ended.values().copied())
        .collect();
    let unnamed: Vec<&Option<Kind>> = kinds
        .iter()
        .filter(|kind| **kind != Some(Kind::ExitPolicyRejected))
        .collect();
    if kinds.is_empty() || !unnamed.is_empty() {
        return Err(format!(
            "refusing seed {seed}: {} opens refused, {unnamed:?} not read as an exit refusal",
            kinds.len()
        ));
    }
    Ok(())
}

const LOST_TUNNEL_SEEDS: &[u64] = &[0, 1];

fn lost_tunnels_check(seed: u64) -> Result<(), String> {
    let outcome = client::run_plan(seed, client::lost_tunnels_plan(seed));
    let observed = &outcome.observed;
    if observed.lost_tunnels == 0 {
        return Err(format!(
            "lost tunnels seed {seed}: no exit circuit was built to lose"
        ));
    }
    let asked = outcome.plan.opens.len() + outcome.plan.later.len();
    let answered = observed.echoed.len() + observed.failed.len();
    if answered < asked {
        return Err(format!(
            "lost tunnels seed {seed}: {answered} of {asked} opens got an answer after {} tunnels were lost",
            observed.lost_tunnels
        ));
    }
    passes("lost tunnels", seed, &outcome)
}

const THROTTLED_SEEDS: &[u64] = &[0, 1];

fn throttled_check(seed: u64) -> Result<(), String> {
    let outcome = client::run_plan(seed, client::throttled_plan(seed));
    let observed = &outcome.observed;
    if observed.released_xoffs == 0 {
        return Err(format!(
            "throttled seed {seed}: the exit held no XOFF to release"
        ));
    }
    if observed.echoed.len() != outcome.plan.opens.len() {
        return Err(format!(
            "throttled seed {seed}: {} of {} opens echoed",
            observed.echoed.len(),
            outcome.plan.opens.len()
        ));
    }
    passes("throttled", seed, &outcome)
}

#[test]
fn a_rate_limited_stream_held_by_xoff_keeps_its_timer() {
    for &seed in THROTTLED_SEEDS {
        if let Err(message) = throttled_check(seed) {
            panic!("{message}");
        }
    }
}

#[test]
fn an_open_whose_begin_cannot_be_sent_still_ends() {
    for &seed in LOST_TUNNEL_SEEDS {
        if let Err(message) = lost_tunnels_check(seed) {
            panic!("{message}");
        }
    }
}

#[test]
fn an_exit_refusal_reads_as_one() {
    for &seed in REFUSING_SEEDS {
        if let Err(message) = refusal_check(seed) {
            panic!("{message}");
        }
    }
}

fn burst_line(seed: u64, outcome: &Outcome) -> String {
    let observed = &outcome.observed;
    let mut waits: Vec<u64> = observed
        .answered_ms
        .iter()
        .filter(|(request, _)| **request < client::JOIN_REQUEST)
        .filter_map(|(request, at_ms)| {
            let asked_ms = (*observed.asked_ms.get(request)?).max(observed.ready_at_ms?);
            Some(at_ms - asked_ms)
        })
        .collect();
    waits.sort_unstable();
    let median_ms = waits.get(waits.len() / 2).copied().unwrap_or(0);
    let last_ms = waits.last().copied().unwrap_or(0);
    let join_ms = observed
        .answered_ms
        .get(&client::JOIN_REQUEST)
        .zip(observed.asked_ms.get(&client::JOIN_REQUEST))
        .map(|(byte_ms, asked_ms)| byte_ms - asked_ms);
    let window: Vec<u64> = observed
        .spans
        .iter()
        .filter(|span| span.component == Component::Circuit && span.event == "window-wait")
        .map(|span| span.elapsed_ms)
        .collect();
    format!(
        "seed {seed} latency {} opens {} answered median {median_ms} last {last_ms} join {join_ms:?} cells {} window-waits {} total {} ms launches {} {:?}",
        outcome.plan.latency_ms,
        outcome.plan.opens.len(),
        observed.sent_after_ready_len / 514,
        window.len(),
        window.iter().sum::<u64>(),
        span_count(outcome, Component::Circuit, "launch"),
        verdict(outcome)
    )
}

#[test]
#[ignore = "lists the first-byte times, cells and window waits of the drawn bursts among SIM_COUNT seeds"]
fn drawn_burst_profile() {
    let count = env("SIM_COUNT", 512);
    let wanted = env("SIM_OPENS_MIN", client::HELLO_BURST_OPENS_MIN);
    let armed = std::env::var("SIM_ARM").ok();
    arm(armed.as_deref());
    for seed in 0..count {
        let plan = client::hunted_plan(seed);
        let opens = u64::try_from(plan.opens.len()).expect("few");
        if plan.fault != client::Fault::None || plan.latency_ms == 0 || opens < wanted {
            continue;
        }
        println!("{}", burst_line(seed, &client::run(seed)));
    }
}

#[test]
fn spare_circuits_relaunch_on_arti_schedule() {
    for &seed in PREEMPTIVE_SEEDS {
        for fault in PREEMPTIVE_FAULTS {
            let outcome = client::run_plan(seed, client::preemptive_plan(seed, fault));
            let Verdict::Pass(_) = verdict(&outcome) else {
                panic!("seed {seed} {fault:?}: {:?}", verdict(&outcome));
            };
        }
    }
}

#[test]
#[ignore = "lists the spare-circuit relaunch and the offline minute of the first SIM_COUNT seeds"]
fn preemptive_rows() {
    for seed in 0..env("SIM_COUNT", 16) {
        let lost = client::run_plan(seed, client::preemptive_plan(seed, Fault::GuardLostAtReady));
        let relaunch = lost
            .observed
            .spare_relaunched_ms
            .zip(lost.observed.hung_up_ms)
            .map(|(at, from)| at - from);
        let offline = client::run_plan(seed, client::preemptive_plan(seed, Fault::OfflineAtReady));
        let back = offline
            .observed
            .spare_relaunched_ms
            .zip(offline.observed.ready_at_ms)
            .map(|(at, ready)| at - ready - client::OFFLINE_MS);
        println!(
            "seed {seed}: relaunch {relaunch:?} ms, lost verdict {:?}; offline connects {}, ticks {}, spare after back {back:?} ms, verdict {:?}",
            short(&verdict(&lost)),
            offline.observed.down_connects,
            offline.observed.down_ticks,
            short(&verdict(&offline)),
        );
    }
}

fn short(verdict: &Verdict) -> String {
    match verdict {
        Verdict::Pass(_) => String::from("pass"),
        other => format!("{other:?}").chars().take(160).collect(),
    }
}
