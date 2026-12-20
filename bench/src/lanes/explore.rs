use super::{load, load_deadline, median, provider_cap};
use crate::browser::Engine;
use crate::env::{Env, Keyed, gathered};
use crate::verdict::{Outcome, Verdict};
use serde_json::json;
use std::collections::HashMap;
use std::sync::mpsc::SyncSender;
use std::time::Instant;

pub struct Plan {
    pub engines: Vec<Engine>,
    pub providers: Vec<String>,
    pub samples: usize,
    pub origin: String,
    pub build: String,
}

#[derive(Default)]
struct Cell {
    loads: Vec<Result<load::Load, String>>,
}

const MIN_FULL_PERCENT_NYM: usize = 60;
const MIN_FULL_PERCENT_OTHER: usize = 85;
const DIRECT_URL_CHARS_MAX: usize = 80;

pub fn min_full(provider: &str, samples: usize) -> usize {
    let percent = if provider == "nym" {
        MIN_FULL_PERCENT_NYM
    } else {
        MIN_FULL_PERCENT_OTHER
    };
    (samples * percent / 100).max(1)
}

pub fn verdict(
    provider: &str,
    loads: &[Result<load::Load, String>],
    not_allowed: &[String],
) -> (Verdict, String) {
    let ran: Vec<&load::Load> = loads.iter().filter_map(|l| l.as_ref().ok()).collect();
    let broken = loads.len() - ran.len();
    if ran.is_empty() || broken * 2 > loads.len() {
        let why = loads
            .iter()
            .find_map(|l| l.as_ref().err().cloned())
            .unwrap_or_else(|| "no loads ran".into());
        return (
            Verdict::BenchBroken,
            format!("{broken} of {} loads could not run: {why}", loads.len()),
        );
    }
    let mut times: Vec<f64> = ran.iter().filter_map(|l| l.full_s).collect();
    times.sort_by(f64::total_cmp);
    let closed = ran.iter().filter(|l| l.closed_s.is_some()).count();
    let wasm = ran.iter().filter(|l| l.host_wasm.unwrap_or(0) > 0).count();
    let summary = format!(
        "{}/{} full, median {:.1} s, worst {:.1} s, closed {closed}, broken {broken}",
        times.len(),
        ran.len(),
        median(&times).unwrap_or(f64::NAN),
        times.last().copied().unwrap_or(f64::NAN),
    );
    if !not_allowed.is_empty() {
        return (
            Verdict::Fail,
            format!("{summary}; went direct: {}", not_allowed.join(", ")),
        );
    }
    if wasm > 0 {
        return (
            Verdict::Fail,
            format!("{summary}; WebAssembly ran in the top document in {wasm} loads"),
        );
    }
    if times.is_empty() && ran.iter().all(|l| load::gateway_failed(&l.console)) {
        return (
            Verdict::BenchBroken,
            format!("{summary}; the gateway didn't connect in any load"),
        );
    }
    if times.len() < min_full(provider, ran.len()) {
        return (Verdict::Fail, summary);
    }
    (Verdict::Pass, summary)
}

type Loaded = ((String, &'static str), Result<load::Load, String>);

fn tasks<'a>(env: &'a Env, plan: &'a Plan, loaded: &'a SyncSender<Loaded>) -> Vec<Keyed<'a>> {
    let mut tasks: Vec<Keyed<'a>> = Vec::new();
    for sample in 0..plan.samples {
        for provider in &plan.providers {
            for &engine in &plan.engines {
                tasks.push(Keyed { key: provider.clone(), run: Box::new(move || {
                    let spec = load::Spec {
                        engine,
                        binary: None,
                        origin: &plan.origin,
                        config: &env.config,
                        provider,
                        deadline: load_deadline(provider),
                        capture: engine != Engine::IosSafari,
                        throttle: None,
                    };
                    let started = Instant::now();
                    let result = load::run(&spec);
                    let line = load::line(
                        &result,
                        json!({ "build": plan.build, "provider": provider, "engine": engine.name(), "sample": sample,
                            "direct": result.as_ref().map(|l| l.direct.iter().map(|d| format!("{} {}", d.method, d.url)).collect::<Vec<_>>()).unwrap_or_default() }),
                        env.busy.since(started),
                    );
                    env.record("explore", &line);
                    let _ = loaded.send(((provider.clone(), engine.name()), result));
                }) });
            }
        }
    }
    tasks
}

fn not_allowed(env: &Env, plan: &Plan, cell: &Cell) -> Vec<String> {
    let mut not_allowed: Vec<String> = cell
        .loads
        .iter()
        .filter_map(|l| l.as_ref().ok())
        .flat_map(|l| l.direct.iter())
        .filter(|d| {
            !d.url.starts_with(&plan.origin)
                && !d.url.starts_with("data:")
                && !d.url.starts_with("blob:")
                && !d.url.starts_with("about:")
        })
        .filter(|d| {
            !env.config
                .direct_allowed(&d.method, &d.url, d.body.as_deref())
        })
        .map(|d| {
            format!(
                "{} {}",
                d.method,
                d.url.chars().take(DIRECT_URL_CHARS_MAX).collect::<String>()
            )
        })
        .collect();
    not_allowed.sort();
    not_allowed.dedup();
    not_allowed
}

pub fn run(env: &Env, plan: &Plan) -> Vec<Outcome> {
    let began = Instant::now();
    let loaded = gathered(|loaded| env.slots.run(&provider_cap, tasks(env, plan, loaded)));
    let mut cells: HashMap<(String, &'static str), Cell> = HashMap::new();
    for (key, result) in loaded {
        cells.entry(key).or_default().loads.push(result);
    }
    let mut outcomes = Vec::new();
    for provider in &plan.providers {
        for &engine in &plan.engines {
            let Some(cell) = cells.get(&(provider.clone(), engine.name())) else {
                continue;
            };
            let not_allowed = not_allowed(env, plan, cell);
            let (verdict, mut reason) = verdict(provider, &cell.loads, &not_allowed);
            if engine == Engine::IosSafari {
                reason.push_str(
                    "; APYs only, direct traffic and top-document WebAssembly aren't observed here",
                );
            }
            outcomes.push(Outcome {
                lane: "explore".into(),
                cell: format!("{} {provider} {}", plan.build, engine.name()),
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
    use serde_json::Value;

    use super::{load, verdict};

    fn strings(value: &Value) -> Vec<String> {
        value
            .as_array()
            .into_iter()
            .flatten()
            .map(|line| line.as_str().unwrap().to_owned())
            .collect()
    }

    fn run(value: &Value) -> Result<load::Load, String> {
        if let Some(error) = value["err"].as_str() {
            return Err(error.to_owned());
        }
        let ran = &value["ok"];
        Ok(load::Load {
            fill_s: ran["fill_s"].as_f64(),
            full_s: ran["full_s"].as_f64(),
            console: strings(&ran["console"]),
            ..load::Load::default()
        })
    }

    #[test]
    fn judges_explore_loads() {
        let vectors: Value =
            serde_json::from_str(include_str!("../../vectors/explore.json")).unwrap();
        let cases = vectors["verdict"].as_array().unwrap();
        assert!(!cases.is_empty(), "explore.json has no verdict cases");
        for case in cases {
            let loads: Vec<_> = case["loads"].as_array().unwrap().iter().map(run).collect();
            let provider = case["provider"].as_str().unwrap();
            let (got, reason) = verdict(provider, &loads, &strings(&case["not_allowed"]));
            assert_eq!(
                got.name(),
                case["verdict"].as_str().unwrap(),
                "{}",
                case["name"]
            );
            if let Some(part) = case["reason_contains"].as_str() {
                assert!(reason.contains(part), "{}: {reason}", case["name"]);
            }
        }
    }
}
