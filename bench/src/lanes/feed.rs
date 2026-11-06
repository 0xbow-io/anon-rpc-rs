//! Does the statistics feed's retry recover from "worker closed"? The failure has
//! to happen for this to say anything, so a run where it never showed is
//! `BenchBroken`.

use super::load;
use crate::browser::Engine;
use crate::env::{Env, Keyed};
use crate::verdict::{Outcome, Verdict};
use serde_json::json;
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub struct Plan {
    pub engine: Engine,
    pub binary: Option<String>,
    pub provider: String,
    pub samples: usize,
    pub deadline: Duration,
    pub throttle: Option<f64>,
    pub origin: String,
}

/// Each load as (when "worker closed" showed, when APYs showed).
pub fn verdict(loads: &[(Option<f64>, Option<f64>)], broken: usize) -> (Verdict, String) {
    let closed: Vec<&(Option<f64>, Option<f64>)> = loads.iter().filter(|l| l.0.is_some()).collect();
    let recovered = closed
        .iter()
        .filter(|(c, f)| matches!((c, f), (Some(c), Some(f)) if f > c))
        .count();
    let reason = format!(
        "{} loads, broken {broken}: closed in {}, recovered {recovered}, filled {}",
        loads.len(),
        closed.len(),
        loads.iter().filter(|l| l.1.is_some()).count(),
    );
    if broken > loads.len() {
        return (Verdict::BenchBroken, reason);
    }
    if closed.is_empty() {
        return (
            Verdict::BenchBroken,
            format!("{reason}; the failure never showed, so this says nothing"),
        );
    }
    if recovered < closed.len() {
        return (Verdict::Fail, reason);
    }
    (Verdict::Pass, reason)
}

pub fn run(env: &Env, plan: &Plan) -> Outcome {
    let began = Instant::now();
    let loads = Mutex::new(Vec::new());
    let broken = Mutex::new(0usize);
    let tasks: Vec<Keyed<'_>> = (0..plan.samples)
        .map(|sample| {
            let (loads, broken) = (&loads, &broken);
            Keyed { key: plan.provider.clone(), run: Box::new(move || {
                let spec = load::Spec {
                    engine: plan.engine,
                    binary: plan.binary.as_deref(),
                    origin: &plan.origin,
                    config: &env.config,
                    provider: &plan.provider,
                    deadline: plan.deadline,
                    capture: false,
                    throttle: plan.throttle,
                };
                let started = Instant::now();
                let result = load::run(&spec);
                env.record("feed", &load::line(&result, json!({ "engine": plan.engine.name(), "binary": plan.binary, "provider": plan.provider, "sample": sample, "throttle": plan.throttle }), env.busy.since(started)));
                match result {
                    Ok(l) => loads.lock().unwrap().push((l.closed_s, l.full_s)),
                    Err(_) => *broken.lock().unwrap() += 1,
                }
            }) }
        })
        .collect();
    env.slots.run(&|_| 2, tasks);
    let (verdict, reason) = verdict(&loads.into_inner().unwrap(), broken.into_inner().unwrap());
    Outcome {
        lane: "feed".into(),
        cell: format!("{} {}", plan.provider, plan.engine.name()),
        verdict,
        reason,
        wall_s: began.elapsed().as_secs_f64(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn says_nothing_without_the_failure() {
        assert_eq!(verdict(&[(None, Some(5.0))], 0).0, Verdict::BenchBroken);
    }

    #[test]
    fn recovery_counts_only_after_the_close() {
        assert_eq!(verdict(&[(Some(10.0), Some(65.0))], 0).0, Verdict::Pass);
        assert_eq!(verdict(&[(Some(10.0), None)], 0).0, Verdict::Fail);
        assert_eq!(verdict(&[(Some(10.0), Some(5.0))], 0).0, Verdict::Fail);
    }

    #[test]
    fn every_closed_load_must_recover() {
        let loads = [(Some(10.0), Some(65.0)), (Some(10.0), None)];
        assert_eq!(verdict(&loads, 0).0, Verdict::Fail);
    }

    #[test]
    fn most_loads_missing_is_broken() {
        assert_eq!(
            verdict(&[(Some(10.0), Some(65.0))], 2).0,
            Verdict::BenchBroken
        );
    }
}
