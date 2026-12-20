use super::load;
use crate::browser::Engine;
use crate::env::{Env, Keyed, gathered};
use crate::verdict::{Outcome, Verdict};
use serde_json::json;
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

const FEED_CAP: usize = 2;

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
    let results = gathered(|results| {
        let tasks: Vec<Keyed<'_>> = (0..plan.samples)
            .map(|sample| {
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
                    let _ = results.send(result.ok().map(|l| (l.closed_s, l.full_s)));
                }) }
            })
            .collect();
        env.slots.run(&|_| FEED_CAP, tasks);
    });
    let broken = results.iter().filter(|result| result.is_none()).count();
    let loads: Vec<_> = results.into_iter().flatten().collect();
    let (verdict, reason) = verdict(&loads, broken);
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
    use serde_json::Value;

    use super::verdict;

    #[test]
    fn recovery_counts_only_after_the_close() {
        let vectors: Value = serde_json::from_str(include_str!("../../vectors/feed.json")).unwrap();
        let cases = vectors["verdict"].as_array().unwrap();
        assert!(!cases.is_empty(), "feed.json has no verdict cases");
        for case in cases {
            let loads: Vec<(Option<f64>, Option<f64>)> = case["loads"]
                .as_array()
                .unwrap()
                .iter()
                .map(|load| (load[0].as_f64(), load[1].as_f64()))
                .collect();
            let broken = usize::try_from(case["broken"].as_u64().unwrap()).unwrap();
            let got = verdict(&loads, broken).0;
            assert_eq!(
                got.name(),
                case["verdict"].as_str().unwrap(),
                "{}",
                case["name"]
            );
        }
    }
}
