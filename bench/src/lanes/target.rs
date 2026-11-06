//! Does a provider meet a production target: at least `target` of loads show APYs
//! within `deadline`, at 95% confidence?
//!
//! The plan is fixed before the first load: the failures allowed, and the fewest
//! loads that prove the target with that many. A run stops at the first failure
//! over the allowance, since it can't pass from there, and never on a run of
//! passes. Loads at once share one window of time, so a result covers that window.

use super::load;
use crate::browser::Engine;
use crate::env::{Env, at_once};
use crate::plan::samples_for;
use crate::verdict::{Outcome, Verdict};
use serde_json::json;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

pub struct Plan {
    pub engine: Engine,
    pub provider: String,
    pub target: f64,
    pub failures: u64,
    pub deadline: Duration,
    pub at_once: usize,
    pub origin: String,
    pub build: String,
    /// Run exactly this many and give no verdict on the target.
    pub loads: Option<u64>,
}

#[derive(Default, Debug)]
pub struct Tally {
    pub filled: u64,
    pub failed: u64,
    pub rate_limited: u64,
    pub broken: u64,
    /// Failed loads whose console shows KPS anchor failures. These are also in `failed`.
    pub anchors: u64,
    /// Loads where no gateway connected. They count neither way, so they void a claim.
    pub gateway: u64,
}

/// A run's verdict. A failure with a rate limit in its text is the endpoint's,
/// counted apart, and it voids the run rather than failing the app. Too many
/// loads that couldn't run void it too.
pub fn verdict(tally: &Tally, planned: u64, allowed: u64) -> (Verdict, String) {
    let done = tally.filled + tally.failed + tally.rate_limited;
    let summary = format!(
        "{} of {done} filled in plan of {planned} allowing {allowed}; {} failed ({} with anchor failures), {} rate limited, {} gateway down, {} could not run",
        tally.filled, tally.failed, tally.anchors, tally.rate_limited, tally.gateway, tally.broken
    );
    if tally.broken * 20 > planned.max(1)
        || tally.rate_limited > 0 && tally.failed <= allowed && done < planned
    {
        return (Verdict::BenchBroken, summary);
    }
    if tally.failed > allowed {
        return (Verdict::Fail, summary);
    }
    if done < planned {
        return (Verdict::BenchBroken, summary);
    }
    if tally.rate_limited > 0 {
        return (
            Verdict::BenchBroken,
            format!("{summary}; rate limits void the claim"),
        );
    }
    (Verdict::Pass, summary)
}

/// A fixed count's verdict: it makes no claim, so it passes once every load has run.
pub fn fixed_count(tally: &Tally, planned: u64) -> (Verdict, String) {
    let done = tally.filled + tally.failed + tally.rate_limited;
    let reason = format!(
        "{} filled, {} failed ({} with anchor failures), {} rate limited, {} gateway down, {} could not run; a fixed count makes no claim",
        tally.filled, tally.failed, tally.anchors, tally.rate_limited, tally.gateway, tally.broken
    );
    if done == 0 || done < planned {
        return (Verdict::BenchBroken, reason);
    }
    (Verdict::Pass, reason)
}

pub fn run(env: &Env, plan: &Plan) -> Outcome {
    let began = Instant::now();
    let planned = plan
        .loads
        .unwrap_or_else(|| samples_for(plan.target, plan.failures));
    println!(
        "plan: {} {} target {} within {} s, {planned} loads, at most {} failures, {} at once",
        plan.provider,
        plan.engine.name(),
        plan.target,
        plan.deadline.as_secs(),
        plan.failures,
        plan.at_once
    );
    let tally = Mutex::new(Tally::default());
    let stop = AtomicBool::new(false);
    let tasks: Vec<Box<dyn FnOnce() + Send + '_>> = (0..planned)
        .map(|sample| {
            let (tally, stop) = (&tally, &stop);
            Box::new(move || {
                if stop.load(Ordering::SeqCst) {
                    return;
                }
                let spec = load::Spec {
                    engine: plan.engine,
                    binary: None,
                    origin: &plan.origin,
                    config: &env.config,
                    provider: &plan.provider,
                    deadline: plan.deadline,
                    capture: false,
                    throttle: None,
                };
                let started = Instant::now();
                let result = load::run(&spec);
                let mut line = load::line(
                    &result,
                    json!({ "build": plan.build, "provider": plan.provider, "engine": plan.engine.name(), "sample": sample, "deadline": plan.deadline.as_secs(), "at_once": plan.at_once }),
                    env.busy.since(started),
                );
                let mut state = tally.lock().unwrap();
                match &result {
                    Ok(load) if load.full_s.is_some() => state.filled += 1,
                    Ok(load) if load::rate_limited(&load.text, &load.console) => {
                        state.rate_limited += 1;
                        line["rate_limited"] = json!(true);
                    }
                    Ok(load) if load::gateway_failed(&load.console) => {
                        state.gateway += 1;
                        line["gateway_down"] = json!(true);
                    }
                    Ok(load) => {
                        state.failed += 1;
                        if load::anchors_failed(&load.console) {
                            state.anchors += 1;
                            line["anchors_failed"] = json!(true);
                        }
                    }
                    Err(_) => state.broken += 1,
                }
                if state.gateway >= 4 || plan.loads.is_none() && state.failed > plan.failures {
                    stop.store(true, Ordering::SeqCst);
                }
                drop(state);
                env.record("target", &line);
            }) as Box<dyn FnOnce() + Send + '_>
        })
        .collect();
    at_once(plan.at_once, tasks);
    let tally = tally.into_inner().unwrap();
    let (verdict, reason) = if plan.loads.is_some() {
        fixed_count(&tally, planned)
    } else {
        verdict(&tally, planned, plan.failures)
    };
    Outcome {
        lane: "target".into(),
        cell: format!(
            "{} {} {} {}s",
            plan.provider,
            plan.engine.name(),
            plan.target,
            plan.deadline.as_secs()
        ),
        verdict,
        reason,
        wall_s: began.elapsed().as_secs_f64(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tally(filled: u64, failed: u64, rate_limited: u64, broken: u64) -> Tally {
        Tally {
            filled,
            failed,
            rate_limited,
            broken,
            anchors: 0,
            gateway: 0,
        }
    }

    #[test]
    fn passes_only_a_finished_plan() {
        assert_eq!(verdict(&tally(299, 0, 0, 0), 299, 0).0, Verdict::Pass);
        assert_eq!(verdict(&tally(472, 1, 0, 0), 473, 1).0, Verdict::Pass);
        assert_eq!(
            verdict(&tally(100, 0, 0, 0), 299, 0).0,
            Verdict::BenchBroken
        );
    }

    #[test]
    fn a_fixed_count_passes_only_when_every_load_ran() {
        assert_eq!(fixed_count(&tally(8, 2, 0, 0), 10).0, Verdict::Pass);
        assert_eq!(fixed_count(&tally(0, 0, 0, 10), 10).0, Verdict::BenchBroken);
        assert_eq!(fixed_count(&tally(0, 0, 0, 0), 0).0, Verdict::BenchBroken);
    }

    #[test]
    fn fails_past_the_allowance() {
        assert_eq!(verdict(&tally(10, 2, 0, 0), 473, 1).0, Verdict::Fail);
    }

    #[test]
    fn a_rate_limit_voids_rather_than_fails_the_app() {
        assert_eq!(
            verdict(&tally(290, 0, 9, 0), 299, 0).0,
            Verdict::BenchBroken
        );
    }

    #[test]
    fn loads_that_could_not_run_void_the_run() {
        assert_eq!(
            verdict(&tally(299, 0, 0, 20), 299, 0).0,
            Verdict::BenchBroken
        );
    }
}
