//! Did a change help or hurt? Two builds, each pair queued together with the order
//! alternating, so failures that cluster in time tend to land on both. The queue
//! starts a pair's arms as slots free up, so they can start apart.

use super::{load, load_deadline, median, provider_cap};
use crate::browser::Engine;
use crate::env::{Env, Keyed};
use crate::plan::sign_test;
use crate::verdict::{Outcome, Verdict};
use serde_json::json;
use std::collections::HashMap;
use std::sync::Mutex;
use std::time::Instant;

pub struct Plan {
    pub engines: Vec<Engine>,
    pub providers: Vec<String>,
    pub pairs: usize,
    pub base: String,
    pub tip: String,
}

/// One pair's two times, `None` where the load didn't fill.
pub type Pair = (Option<f64>, Option<f64>);

/// `Fail` when the tip fills clearly less often than the base, or is slower with
/// a split a sign test finds unlikely by chance. The two thresholds are fixed
/// before the first sample. `BenchBroken` when most of the `requested` pairs
/// couldn't run.
pub fn verdict(pairs: &[Pair], requested: usize) -> (Verdict, String) {
    if pairs.is_empty() || pairs.len() * 2 < requested {
        return (
            Verdict::BenchBroken,
            format!("{} of {requested} pairs ran", pairs.len()),
        );
    }
    let n = pairs.len();
    let filled = |pick: fn(&Pair) -> Option<f64>| -> Vec<f64> {
        let mut times: Vec<f64> = pairs.iter().filter_map(pick).collect();
        times.sort_by(f64::total_cmp);
        times
    };
    let base = filled(|p| p.0);
    let tip = filled(|p| p.1);
    if base.is_empty() && tip.is_empty() {
        return (
            Verdict::BenchBroken,
            format!("neither build filled in any of {n} pairs, so nothing was compared"),
        );
    }
    // A load that didn't fill counts as slower than one that did.
    let (mut tip_slower, mut tip_faster) = (0u64, 0u64);
    for (b, t) in pairs {
        match (b, t) {
            (Some(b), Some(t)) if t > b => tip_slower += 1,
            (Some(b), Some(t)) if t < b => tip_faster += 1,
            (Some(_), None) => tip_slower += 1,
            (None, Some(_)) => tip_faster += 1,
            _ => {}
        }
    }
    let p = sign_test(tip_slower, tip_faster);
    let reason = format!(
        "{n} of {requested} pairs: base {}/{n} median {:.1} s, tip {}/{n} median {:.1} s; tip slower {tip_slower}, faster {tip_faster}, sign test p {p:.3}",
        base.len(),
        median(&base).unwrap_or(f64::NAN),
        tip.len(),
        median(&tip).unwrap_or(f64::NAN),
    );
    let lost = base.len().saturating_sub(tip.len());
    if lost * 4 > n || (p < 0.01 && tip_slower > tip_faster) {
        return (Verdict::Fail, reason);
    }
    (Verdict::Pass, reason)
}

/// Provider, engine, and pair index.
type PairKey = (String, &'static str, usize);
/// `None` until the load ends, then its all-rows fill time, if it filled.
type Arm = Option<Option<f64>>;

pub fn run(env: &Env, plan: &Plan) -> Vec<Outcome> {
    let began = Instant::now();
    let times: Mutex<HashMap<PairKey, [Arm; 2]>> = Mutex::new(HashMap::new());
    let mut tasks: Vec<Keyed<'_>> = Vec::new();
    for pair in 0..plan.pairs {
        for provider in &plan.providers {
            for &engine in &plan.engines {
                // The order alternates, so neither arm always starts first.
                let arms = if pair % 2 == 0 { [0, 1] } else { [1, 0] };
                for arm in arms {
                    let times = &times;
                    tasks.push(Keyed { key: provider.clone(), run: Box::new(move || {
                        let origin = if arm == 0 { &plan.base } else { &plan.tip };
                        let spec = load::Spec {
                            engine,
                            binary: None,
                            origin,
                            config: &env.config,
                            provider,
                            deadline: load_deadline(provider),
                            capture: false,
                            throttle: None,
                        };
                        let started = Instant::now();
                        let result = load::run(&spec);
                        let line = load::line(
                            &result,
                            json!({ "arm": if arm == 0 { "base" } else { "tip" }, "pair": pair, "provider": provider, "engine": engine.name() }),
                            env.busy.since(started),
                        );
                        env.record("compare", &line);
                        if let Ok(load) = result {
                            times.lock().unwrap().entry((provider.clone(), engine.name(), pair)).or_default()[arm] = Some(load.full_s);
                        }
                    }) });
                }
            }
        }
    }
    env.slots.run(&provider_cap, tasks);
    let times = times.into_inner().unwrap();
    let mut outcomes = Vec::new();
    for provider in &plan.providers {
        for &engine in &plan.engines {
            // A pair with an arm that could not run says nothing.
            let pairs: Vec<Pair> = (0..plan.pairs)
                .filter_map(|pair| {
                    let arms = times.get(&(provider.clone(), engine.name(), pair))?;
                    Some(((arms[0])?, (arms[1])?))
                })
                .collect();
            let (verdict, reason) = verdict(&pairs, plan.pairs);
            outcomes.push(Outcome {
                lane: "compare".into(),
                cell: format!("{provider} {}", engine.name()),
                verdict,
                reason,
                wall_s: began.elapsed().as_secs_f64(),
            });
        }
    }
    outcomes
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn close_results_pass() {
        let pairs: Vec<Pair> = (0..8)
            .map(|i| (Some(10.0), Some(if i % 2 == 0 { 9.0 } else { 11.0 })))
            .collect();
        assert_eq!(verdict(&pairs, 8).0, Verdict::Pass);
    }

    #[test]
    fn a_clearly_slower_tip_fails() {
        let pairs: Vec<Pair> = (0..10).map(|_| (Some(10.0), Some(20.0))).collect();
        assert_eq!(verdict(&pairs, 10).0, Verdict::Fail);
    }

    #[test]
    fn a_tip_that_stops_filling_fails() {
        let pairs: Vec<Pair> = (0..8)
            .map(|i| (Some(10.0), if i < 3 { None } else { Some(10.0) }))
            .collect();
        assert_eq!(verdict(&pairs, 8).0, Verdict::Fail);
    }

    #[test]
    fn nothing_filling_compares_nothing() {
        let pairs: Vec<Pair> = (0..8).map(|_| (None, None)).collect();
        assert_eq!(verdict(&pairs, 8).0, Verdict::BenchBroken);
    }

    #[test]
    fn most_pairs_missing_is_broken() {
        assert_eq!(verdict(&[], 8).0, Verdict::BenchBroken);
        assert_eq!(
            verdict(&[(Some(10.0), Some(9.0))], 8).0,
            Verdict::BenchBroken
        );
    }
}
