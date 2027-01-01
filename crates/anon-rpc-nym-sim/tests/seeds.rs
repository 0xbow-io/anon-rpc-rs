use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicUsize, Ordering};

use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::mix::{Cover, PENDING_MAX};
use anon_rpc_nym::sim::CANARIES;
use anon_rpc_nym::tunnel::EXIT_SILENT;
use anon_rpc_nym_sim::exit::Manner;
use anon_rpc_nym_sim::world::{DEEP_SOCKET_BYTES, GATEWAY_WIRE, Outcome, Plan, SECOND, run};

const SEEDS: u64 = 6;

type Check = fn(&Plan, &Outcome) -> Result<(), String>;

struct Scenario {
    name: &'static str,
    plan: fn() -> Plan,
    check: Check,
}

fn served(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    if let Some(failure) = &outcome.failure {
        return Err(failure.clone());
    }
    if let Some(kind) = outcome.ended {
        return Err(format!("the client ended: {kind:?}"));
    }
    if outcome.finished != plan.fetches.len() {
        return Err(format!("only {} fetches finished", outcome.finished));
    }
    Ok(())
}

fn few_resends(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    let counters = &outcome.counters;
    if counters.resent * 10 > counters.real_sent {
        return Err(format!(
            "{} of {} fragments were sent again though none was lost",
            counters.resent, counters.real_sent
        ));
    }
    Ok(())
}

fn links_in_two_round_trips(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    let linked = outcome.linked_at.ok_or("the link never opened")?;
    if linked >= 5 * GATEWAY_WIRE {
        return Err(format!("the link took {} ms to open", linked / 1_000_000));
    }
    Ok(())
}

fn quick_second_exit(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    second_exit(plan, outcome)?;
    let ready = outcome.ready_at.ok_or("no exit was ready")?;
    if ready > 2 * EXIT_SILENT {
        return Err(format!("a silent exit cost {} ms", ready / 1_000_000));
    }
    Ok(())
}

fn first_exit_late(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    if outcome.exits_tried != 1 {
        return Err(format!("{} exits were tried", outcome.exits_tried));
    }
    Ok(())
}

fn waits_for_the_directory(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    let fresh = plan.aged_until.ok_or("the directory was fresh")?;
    let linked = outcome.linked_at.ok_or("the link never opened")?;
    let packet = outcome.packet_at.ok_or("no packet arrived")?;
    if packet < fresh {
        return Err("a packet went through an expired directory".to_owned());
    }
    if linked - fresh > 2 * GATEWAY_WIRE || !outcome.link_losses.is_empty() {
        return Err(format!("the link opened at {} ms", linked / 1_000_000));
    }
    Ok(())
}

fn few_stalls(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    let counters = &outcome.counters;
    if counters.resent * 12 > counters.real_sent {
        return Err(format!(
            "{} of {} fragments waited out the resend timer",
            counters.resent, counters.real_sent
        ));
    }
    Ok(())
}

fn first_exit(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    few_resends(plan, outcome)?;
    if outcome.exits_tried != 1 {
        return Err(format!("{} exits were tried", outcome.exits_tried));
    }
    Ok(())
}

fn second_exit(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    if outcome.exits_tried != 2 {
        return Err(format!("{} exits were tried", outcome.exits_tried));
    }
    Ok(())
}

fn one_link_lost(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    let Some((at, Kind::GatewayUnavailable)) = outcome.link_losses.first() else {
        return Err("the stalled gateway was never given up".to_owned());
    };
    let stalled = plan.stall_at.unwrap_or(*at);
    if at - stalled > 10 * SECOND {
        return Err("the stalled gateway was given up late".to_owned());
    }
    Ok(())
}

fn none_abandoned(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    match outcome.counters.abandoned {
        0 => Ok(()),
        lost => Err(format!("{lost} fragments were given up")),
    }
}

fn delivered_once(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    if outcome.packets_delivered > outcome.packets_made {
        return Err(format!(
            "the exit made {} packets and the app got {}",
            outcome.packets_made, outcome.packets_delivered
        ));
    }
    Ok(())
}

fn few_blocks(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    if outcome.blocks_most > 300 {
        return Err(format!(
            "the exit holds {} reply blocks",
            outcome.blocks_most
        ));
    }
    Ok(())
}

fn keeps_running(_: &Plan, outcome: &Outcome) -> Result<(), String> {
    match outcome.pending_most {
        0..=PENDING_MAX => Ok(()),
        most => Err(format!("{most} packets wait for an ack")),
    }
}

fn downloads_at_full_pace(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    let took = outcome.at - outcome.ready_at.ok_or("no exit was ready")?;
    if took > 128 * SECOND / 10 {
        return Err(format!("the download took {} ms", took / 1_000_000));
    }
    Ok(())
}

fn full_pace_after_a_pause(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    let (_, paused) = plan.pause_at.ok_or("the link never paused")?;
    let took = outcome.at - outcome.ready_at.ok_or("no exit was ready")?;
    if outcome.counters.resent > 40 || took > paused + 25 * SECOND {
        return Err(format!("the download took {} ms", took / 1_000_000));
    }
    Ok(())
}

fn fills_a_narrow_uplink(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    let took = outcome.at - outcome.ready_at.ok_or("no exit was ready")?;
    if took > 42 * SECOND {
        return Err(format!("the download took {} ms", took / 1_000_000));
    }
    Ok(())
}

fn fresh_blocks(plan: &Plan, outcome: &Outcome) -> Result<(), String> {
    served(plan, outcome)?;
    if outcome.blocks_after_retiring < 40 {
        return Err(format!(
            "the exit held {} usable reply blocks once the old key was gone",
            outcome.blocks_after_retiring
        ));
    }
    Ok(())
}

fn impostor_refused(_: &Plan, outcome: &Outcome) -> Result<(), String> {
    match outcome.ended {
        Some(Kind::GatewayUnavailable) | None => Err("the impostor was not refused".to_owned()),
        Some(_) => Ok(()),
    }
}

const SCENARIOS: &[Scenario] = &[
    Scenario {
        name: "honest",
        plan: Plan::default,
        check: first_exit,
    },
    Scenario {
        name: "lossy",
        plan: || Plan {
            loss_per_mille: 20,
            duplicate_per_mille: 30,
            jitter_ms: 200,
            ..Plan::default()
        },
        check: none_abandoned,
    },
    Scenario {
        name: "small calls, lossy",
        plan: || Plan {
            loss_per_mille: 15,
            fetches: vec![(600, 300); 40],
            ..Plan::default()
        },
        check: few_stalls,
    },
    Scenario {
        name: "link",
        plan: Plan::default,
        check: links_in_two_round_trips,
    },
    Scenario {
        name: "aged directory",
        plan: || Plan {
            aged_until: Some(9 * SECOND),
            ..Plan::default()
        },
        check: waits_for_the_directory,
    },
    Scenario {
        name: "slow mixnet",
        plan: || Plan {
            hop_ms: 350,
            fetches: vec![(4_000, 700)],
            ..Plan::default()
        },
        check: first_exit_late,
    },
    Scenario {
        name: "slow uplink",
        plan: || Plan {
            uplink_bytes_per_second: 60_000,
            ..Plan::default()
        },
        check: few_resends,
    },
    Scenario {
        name: "uplink below cover",
        plan: || Plan {
            uplink_bytes_per_second: 24_000,
            limit: 240 * SECOND,
            ..Plan::default()
        },
        check: served,
    },
    Scenario {
        name: "reduced cover, idle",
        plan: || Plan {
            cover: Cover::Reduced,
            idle: 250 * SECOND,
            limit: 900 * SECOND,
            ..Plan::default()
        },
        check: served,
    },
    Scenario {
        name: "stalled gateway",
        plan: || Plan {
            stall_at: Some(2 * SECOND),
            fetches: vec![(600_000, 700)],
            ..Plan::default()
        },
        check: one_link_lost,
    },
    Scenario {
        name: "dropped link",
        plan: || Plan {
            hang_up_at: Some(2 * SECOND),
            fetches: vec![(200_000, 700)],
            ..Plan::default()
        },
        check: served,
    },
    Scenario {
        name: "rotation",
        plan: || Plan {
            rotate_at: Some(12 * SECOND),
            retire_at: Some(25 * SECOND),
            idle: 30 * SECOND,
            fetches: vec![(200_000, 700), (200_000, 300)],
            ..Plan::default()
        },
        check: fresh_blocks,
    },
    Scenario {
        name: "download over a late mixnet",
        plan: || Plan {
            hop_ms: 120,
            fetches: vec![(1_500_000, 300)],
            ..Plan::default()
        },
        check: downloads_at_full_pace,
    },
    Scenario {
        name: "paused link",
        plan: || Plan {
            hop_ms: 120,
            patient_server: true,
            socket_bytes: DEEP_SOCKET_BYTES,
            pause_at: Some((8 * SECOND, 4 * SECOND)),
            fetches: vec![(3_000_000, 300)],
            ..Plan::default()
        },
        check: full_pace_after_a_pause,
    },
    Scenario {
        name: "download over a narrow uplink",
        plan: || Plan {
            hop_ms: 120,
            patient_server: true,
            uplink_bytes_per_second: 100_000,
            fetches: vec![(3_000_000, 300)],
            ..Plan::default()
        },
        check: fills_a_narrow_uplink,
    },
    Scenario {
        name: "blocks run out",
        plan: || Plan {
            fetches: vec![(600_000, 100)],
            ..Plan::default()
        },
        check: served,
    },
    Scenario {
        name: "asleep",
        plan: || Plan {
            sleep_at: Some((2 * SECOND, 40 * SECOND)),
            fetches: vec![(200_000, 700)],
            limit: 200 * SECOND,
            ..Plan::default()
        },
        check: served,
    },
    Scenario {
        name: "silent exit",
        plan: || Plan {
            exits: [Manner::NeverAnswers, Manner::Honest, Manner::Honest],
            ..Plan::default()
        },
        check: quick_second_exit,
    },
    Scenario {
        name: "refusing exit",
        plan: || Plan {
            exits: [Manner::Refuses, Manner::Honest, Manner::Honest],
            ..Plan::default()
        },
        check: second_exit,
    },
    Scenario {
        name: "stale connect reply",
        plan: || Plan {
            exits: [
                Manner::AnswersWrongRequestFirst,
                Manner::Honest,
                Manner::Honest,
            ],
            ..Plan::default()
        },
        check: second_exit,
    },
    Scenario {
        name: "exit sends twice",
        plan: || Plan {
            exits: [Manner::SendsTwice, Manner::Honest, Manner::Honest],
            ..Plan::default()
        },
        check: delivered_once,
    },
    Scenario {
        name: "acks stop during a download",
        plan: || Plan {
            hop_ms: 120,
            sleep_at: Some((8 * SECOND, 20 * SECOND)),
            acks_end_at: 28 * SECOND + 600 * SECOND / 1_000,
            fetches: vec![(12_000_000, 300)],
            limit: 70 * SECOND,
            ..Plan::default()
        },
        check: keeps_running,
    },
    Scenario {
        name: "stranger asks for blocks",
        plan: || Plan {
            exits: [Manner::AsksAsStranger, Manner::Honest, Manner::Honest],
            fetches: vec![(100_000, 700), (4_000, 100)],
            idle: 15 * SECOND,
            ..Plan::default()
        },
        check: few_blocks,
    },
    Scenario {
        name: "impostor gateway",
        plan: || Plan {
            impostor: true,
            ..Plan::default()
        },
        check: impostor_refused,
    },
];

const CAUGHT_BY: &[(&str, &str)] = &[
    ("acks-never-late", "slow uplink"),
    ("blocks-ignore-demand", "download over a late mixnet"),
    ("exit-any-connect-reply", "stale connect reply"),
    ("exit-left-quiet", "reduced cover, idle"),
    ("fragment-finished-set-reopened", "exit sends twice"),
    ("gateway-skip-signature", "impostor gateway"),
    (
        "late-mixnet-reads-as-a-queue",
        "download over a late mixnet",
    ),
    ("link-full-stays-due", "stalled gateway"),
    ("link-silence-ignored", "stalled gateway"),
    ("aged-directory-mixes", "aged directory"),
    ("link-waits-for-the-claim", "link"),
    ("mix-copies-everything", "download over a late mixnet"),
    ("mix-never-resends", "lossy"),
    ("mix-sends-one-copy", "small calls, lossy"),
    ("silent-exit-waits-in-full", "silent exit"),
    ("slow-mixnet-blames-the-exit", "slow mixnet"),
    ("pace-ignores-delivery", "download over a narrow uplink"),
    ("pause-reads-as-a-queue", "paused link"),
    ("reply-stranger-gets-blocks", "stranger asks for blocks"),
    ("rotation-keeps-old-blocks", "rotation"),
];

fn failing(scenario: &Scenario, seed: u64, armed: Option<&'static str>) -> Option<String> {
    let plan = (scenario.plan)();
    let outcome = run(seed, plan.clone(), armed);
    let reason = (scenario.check)(&plan, &outcome).err()?;
    Some(format!(
        "{} seed {seed}: {reason}\n    {outcome:?}",
        scenario.name
    ))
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

#[test]
fn every_scenario_holds() {
    let runs: Vec<(&Scenario, u64)> = SCENARIOS
        .iter()
        .flat_map(|scenario| (0..SEEDS).map(move |seed| (scenario, seed)))
        .collect();
    let failures: Vec<String> =
        on_every_core(&runs, |&(scenario, seed)| failing(scenario, seed, None))
            .into_iter()
            .flatten()
            .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn the_same_seed_gives_the_same_run() {
    let first = run(3, Plan::default(), None);
    let second = run(3, Plan::default(), None);
    assert_eq!(first.digest, second.digest);
    assert_eq!(first.wakes, second.wakes);
}

#[test]
fn every_canary_is_caught() {
    let missed: Vec<&str> = on_every_core(CANARIES, |canary| {
        let named = CAUGHT_BY.iter().find(|(name, _)| *name == canary.name);
        let scenario = named.and_then(|(_, by)| SCENARIOS.iter().find(|one| one.name == *by));
        let caught = scenario.and_then(|scenario| {
            (0..SEEDS).find_map(|seed| failing(scenario, seed, Some(canary.name)))
        });
        let Some(failure) = caught else {
            return Some(canary.name);
        };
        println!("{}: caught: {failure}", canary.name);
        None
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(missed.is_empty(), "no scenario catches {missed:?}");
}
