use crate::plan::{Fault, Plan, plan};
use crate::run::run;
use crate::verdict::{Verdict, verdict};

pub const STORAGE_SEEDS: &[u64] = &[0, 1];
const STORAGE_FAULTS: [Fault; 3] = [Fault::RenameFails, Fault::RemoveFails, Fault::LockFails];

fn storage_plan(seed: u64, fault: Fault) -> Plan {
    Plan {
        fault,
        warm: fault == Fault::RemoveFails,
        upgrade: None,
        refresh: None,
        ..plan(seed)
    }
}

pub fn storage_checks(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    for fault in STORAGE_FAULTS {
        let outcome = run(seed, storage_plan(seed, fault), armed);
        match verdict(&outcome) {
            Verdict::Pass(_) => {}
            other => return Err(format!("{fault:?}: {other:?}")),
        }
    }
    Ok(())
}

#[test]
fn failed_renames_removes_and_locks_hold() {
    for &seed in STORAGE_SEEDS {
        storage_checks(seed, None).unwrap_or_else(|reason| panic!("storage seed {seed}: {reason}"));
    }
}
