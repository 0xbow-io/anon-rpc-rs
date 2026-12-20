use super::{insert, load};
use crate::browser::Engine;
use crate::env::{Env, at_once, owned};
use crate::plan::samples_for;
use crate::verdict::{Outcome, Verdict};
use serde_json::{Value, json};
use std::sync::mpsc::{SyncSender, sync_channel};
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
    pub loads: Option<u64>,
}

const BROKEN_SHARE_DIVISOR: u64 = 20;
const GATEWAY_DOWN_LOADS_STOP: u64 = 4;

#[derive(Default, Debug)]
pub struct Tally {
    pub filled: u64,
    pub failed: u64,
    pub rate_limited: u64,
    pub broken: u64,
    pub anchors: u64,
    pub gateway: u64,
}

pub fn verdict(tally: &Tally, planned: u64, allowed: u64) -> (Verdict, String) {
    let done = tally.filled + tally.failed + tally.rate_limited;
    let summary = format!(
        "{} of {done} filled in plan of {planned} allowing {allowed}; {} failed ({} with anchor failures), {} rate limited, {} gateway down, {} could not run",
        tally.filled, tally.failed, tally.anchors, tally.rate_limited, tally.gateway, tally.broken
    );
    if tally.broken * BROKEN_SHARE_DIVISOR > planned.max(1)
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

fn count_load(state: &mut Tally, result: &Result<load::Load, String>, line: &mut Value) {
    match result {
        Ok(load) if load.full_s.is_some() => state.filled += 1,
        Ok(load) if load::rate_limited(&load.text, &load.console) => {
            state.rate_limited += 1;
            insert(line, "rate_limited", json!(true));
        }
        Ok(load) if load::gateway_failed(&load.console) => {
            state.gateway += 1;
            insert(line, "gateway_down", json!(true));
        }
        Ok(load) => {
            state.failed += 1;
            if load::anchors_failed(&load.console) {
                state.anchors += 1;
                insert(line, "anchors_failed", json!(true));
            }
        }
        Err(_) => state.broken += 1,
    }
}

enum Note {
    Go(SyncSender<bool>),
    Loaded(Box<(Result<load::Load, String>, Value)>),
}

#[derive(Default)]
struct Progress {
    tally: Tally,
    stop: bool,
}

impl Progress {
    fn note(&mut self, env: &Env, plan: &Plan, note: Note) {
        match note {
            Note::Go(reply) => {
                let _ = reply.send(!self.stop);
            }
            Note::Loaded(loaded) => {
                let (result, mut line) = *loaded;
                count_load(&mut self.tally, &result, &mut line);
                if self.tally.gateway >= GATEWAY_DOWN_LOADS_STOP
                    || plan.loads.is_none() && self.tally.failed > plan.failures
                {
                    self.stop = true;
                }
                env.record("target", &line);
            }
        }
    }
}

fn one_load(env: &Env, plan: &Plan, sample: u64, progress: &SyncSender<Note>) {
    let (reply, answer) = sync_channel(1);
    let go = progress.send(Note::Go(reply)).is_ok() && answer.recv().unwrap_or(false);
    if !go {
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
    let line = load::line(
        &result,
        json!({ "build": plan.build, "provider": plan.provider, "engine": plan.engine.name(), "sample": sample, "deadline": plan.deadline.as_secs(), "at_once": plan.at_once }),
        env.busy.since(started),
    );
    let _ = progress.send(Note::Loaded(Box::new((result, line))));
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
    let apply = |progress: &mut Progress, note| progress.note(env, plan, note);
    let Progress { tally, .. } = owned(Progress::default(), apply, |progress| {
        let tasks: Vec<Box<dyn FnOnce() + Send + '_>> = (0..planned)
            .map(|sample| {
                Box::new(move || one_load(env, plan, sample, progress))
                    as Box<dyn FnOnce() + Send + '_>
            })
            .collect();
        at_once(plan.at_once, tasks);
    });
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
    use serde_json::Value;

    use super::{Tally, fixed_count, verdict};

    fn cases<'a>(vectors: &'a Value, key: &str) -> &'a [Value] {
        let cases = vectors[key].as_array().unwrap();
        assert!(!cases.is_empty(), "target.json has no {key} cases");
        cases
    }

    fn number(case: &Value, key: &str) -> u64 {
        case[key].as_u64().unwrap()
    }

    fn tally(value: &Value) -> Tally {
        Tally {
            filled: number(value, "filled"),
            failed: number(value, "failed"),
            rate_limited: number(value, "rate_limited"),
            broken: number(value, "broken"),
            anchors: 0,
            gateway: 0,
        }
    }

    #[test]
    fn passes_only_a_finished_plan() {
        let vectors: Value =
            serde_json::from_str(include_str!("../../vectors/target.json")).unwrap();
        for case in cases(&vectors, "verdict") {
            let (planned, allowed) = (number(case, "planned"), number(case, "allowed"));
            let got = verdict(&tally(&case["tally"]), planned, allowed).0;
            assert_eq!(
                got.name(),
                case["verdict"].as_str().unwrap(),
                "{}",
                case["name"]
            );
        }
        for case in cases(&vectors, "fixed_count") {
            let got = fixed_count(&tally(&case["tally"]), number(case, "planned")).0;
            assert_eq!(
                got.name(),
                case["verdict"].as_str().unwrap(),
                "{}",
                case["name"]
            );
        }
    }
}
