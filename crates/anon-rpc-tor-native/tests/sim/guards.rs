use anon_rpc_tor_sim::Draw as _;
use anon_rpc_tor_sim::client::GUARDS;

use crate::plan::{Fault, Plan, plan, seeded};
use crate::run::run;
use crate::verdict::{Verdict, verdict};

pub const GUARD_SEEDS: &[u64] = &[0, 1];

fn guard_faults(seed: u64) -> [Fault; 3] {
    let mut rng = seeded(seed, b"native-guard-fault");
    let relay = usize::try_from(rng.draw(GUARDS as u64)).expect("few guards");
    [
        Fault::RefusedConnect { relay },
        Fault::BlackHole { relay },
        Fault::MuteRelay { relay },
    ]
}

fn guard_plan(seed: u64, fault: Fault) -> Plan {
    Plan {
        fault,
        warm: false,
        upgrade: None,
        refresh: None,
        ..plan(seed)
    }
}

pub fn guard_checks(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    for fault in guard_faults(seed) {
        let outcome = run(seed, guard_plan(seed, fault), armed);
        match verdict(&outcome) {
            Verdict::Pass(_) => {}
            other => return Err(format!("{fault:?}: {other:?}")),
        }
    }
    Ok(())
}

#[test]
fn a_guard_that_refuses_hides_or_stays_mute_is_passed_over() {
    for &seed in GUARD_SEEDS {
        guard_checks(seed, None).unwrap_or_else(|reason| panic!("guard seed {seed}: {reason}"));
    }
}

#[test]
fn the_deadline_canaries_are_caught_by_a_guard_fault() {
    for canary in ["ignore-connect-deadline", "ignore-handshake-deadline"] {
        let caught = GUARD_SEEDS
            .iter()
            .find_map(|&seed| guard_checks(seed, Some(canary)).err());
        let reason = caught.unwrap_or_else(|| panic!("no guard seed catches {canary}"));
        println!("canary {canary}: {reason}");
    }
}
