//! Does `/explore` show APYs, and does the page send only what it may send
//! directly?

use super::{load, load_deadline, median, provider_cap};
use crate::browser::Engine;
use crate::env::{Env, Keyed};
use crate::verdict::{Outcome, Verdict};
use serde_json::json;
use std::collections::HashMap;
use std::sync::Mutex;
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

/// The least loads of `samples` that must fill for a cell to pass. A per-change
/// pass catches large regressions, and Nym draws a dead worker about one time in
/// eight.
pub fn min_full(provider: &str, samples: usize) -> usize {
    let share = if provider == "nym" { 0.6 } else { 0.85 };
    (((samples as f64) * share).floor() as usize).max(1)
}

/// A cell's verdict from its loads and the direct requests the config doesn't
/// allow.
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

pub fn run(env: &Env, plan: &Plan) -> Vec<Outcome> {
    let began = Instant::now();
    let cells: Mutex<HashMap<(String, &'static str), Cell>> = Mutex::new(HashMap::new());
    let mut tasks: Vec<Keyed<'_>> = Vec::new();
    for sample in 0..plan.samples {
        for provider in &plan.providers {
            for &engine in &plan.engines {
                let cells = &cells;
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
                    cells.lock().unwrap().entry((provider.clone(), engine.name())).or_default().loads.push(result);
                }) });
            }
        }
    }
    env.slots.run(&provider_cap, tasks);
    let cells = cells.into_inner().unwrap();
    let mut outcomes = Vec::new();
    for provider in &plan.providers {
        for &engine in &plan.engines {
            let Some(cell) = cells.get(&(provider.clone(), engine.name())) else {
                continue;
            };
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
                        d.url.chars().take(80).collect::<String>()
                    )
                })
                .collect();
            not_allowed.sort();
            not_allowed.dedup();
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
    use super::*;

    fn full(seconds: f64) -> Result<load::Load, String> {
        Ok(load::Load {
            fill_s: Some(seconds),
            full_s: Some(seconds),
            ..load::Load::default()
        })
    }

    #[test]
    fn one_load_must_fill() {
        assert_eq!(verdict("nox", &[empty()], &[]).0, Verdict::Fail);
    }

    // A real line from the 2026-11-05 per-change pass, when the gateway stopped
    // answering.
    #[test]
    fn a_dead_gateway_is_not_the_apps_failure() {
        let down = Ok(load::Load {
            console: vec!["warn: [worker] [11.170] [tor_js] Fast bootstrap failed (continuing normally): JsValue(Error: all gateways failed for /bootstrap.zip.zst: 152.236.3.22:12298:uEiCH0VdbhryzJcMtCfB0vLA4sOvHdQ4hq5w7CopcwU59bQ: peer connection failed".to_owned()],
            ..load::Load::default()
        });
        assert_eq!(verdict("tor-js", &[down], &[]).0, Verdict::BenchBroken);
    }

    fn empty() -> Result<load::Load, String> {
        Ok(load::Load::default())
    }

    #[test]
    fn a_missing_report_is_broken_not_passed() {
        assert_eq!(verdict("nox", &[], &[]).0, Verdict::BenchBroken);
        let broken = vec![
            Err("no browser".to_owned()),
            Err("no browser".to_owned()),
            full(1.0),
        ];
        assert_eq!(verdict("nox", &broken, &[]).0, Verdict::BenchBroken);
    }

    #[test]
    fn direct_traffic_fails_even_when_full() {
        let loads = vec![full(1.0), full(2.0)];
        let (verdict, reason) = verdict("nox", &loads, &["POST https://x/".to_owned()]);
        assert_eq!(verdict, Verdict::Fail);
        assert!(reason.contains("POST https://x/"));
    }

    #[test]
    fn nym_is_allowed_its_dead_workers_and_others_are_not() {
        let mut loads: Vec<_> = (0..5).map(|_| full(1.0)).collect();
        loads.extend((0..3).map(|_| empty()));
        assert_eq!(verdict("nym", &loads, &[]).0, Verdict::Pass);
        assert_eq!(verdict("nox", &loads, &[]).0, Verdict::Fail);
    }
}
