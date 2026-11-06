//! The two passes: a per-change one that catches large regressions, and a release
//! one that answers every question. Lanes in a stage run together, and `Slots` keeps
//! each provider under its cap across all of them.

use super::{
    app_drop, compare, e2e, explore, feed, load, load_deadline, native, transport, two_tab,
};
use crate::browser::Engine;
use crate::env::Env;
use crate::relay::DropMode;
use crate::verdict::{Outcome, Verdict};
use std::sync::Mutex;
use std::time::{Duration, Instant};
use transport::{Cell, Shape};

/// Slowest report seen: tor-js on Firefox, 107 s.
const E2E_DEADLINE: Duration = Duration::from_secs(240);

pub struct Plan {
    pub release: bool,
    pub tip: String,
    pub base: Option<String>,
    pub harness: String,
    pub allow_shared: bool,
    pub providers: Vec<String>,
    /// Whether the native app lanes run. They don't depend on `providers`.
    pub native: bool,
    /// Skips the phones, for a run beside another that's using them.
    pub skip_devices: bool,
}

fn cell(
    name: &str,
    provider: &str,
    setup: &str,
    engine: Engine,
    shape: &Shape,
    min_answered: f64,
    samples: usize,
) -> Cell {
    Cell {
        name: format!("{name} {provider} {setup} {}", engine.name()),
        provider: provider.to_owned(),
        setup: setup.to_owned(),
        engine,
        shape: shape.clone(),
        min_answered,
        samples,
    }
}

/// The transport lane's cells, by the question each answers.
pub fn preset(name: &str, samples: usize) -> Result<Vec<Cell>, String> {
    let mut cells = Vec::new();
    let engines = [Engine::Chrome, Engine::Firefox];
    // A relay needs loopback WebRTC, which Firefox refuses even with its prefs set.
    let relayed = [Engine::Chrome];
    match name {
        // Do `current` and `simple` differ under a gateway drop, and does a keyed
        // worker recover? 30 s in, 150 s down, 90 s after.
        "gateway" => {
            let shape = Shape {
                seconds: 270,
                gateway: Some((30, 150, DropMode::Restart)),
                ..Shape::page()
            };
            for engine in relayed {
                for setup in ["current", "simple"] {
                    cells.push(cell(
                        "gateway", "tor-js", setup, engine, &shape, 0.85, samples,
                    ));
                }
            }
        }
        // The same with flows that survive.
        "partition" => {
            let shape = Shape {
                seconds: 120,
                gateway: Some((30, 30, DropMode::Partition)),
                ..Shape::page()
            };
            for engine in relayed {
                for setup in ["current", "simple"] {
                    cells.push(cell(
                        "partition",
                        "tor-js",
                        setup,
                        engine,
                        &shape,
                        0.85,
                        samples,
                    ));
                }
            }
        }
        // A statistics host fails for 60 s. A healthy worker can retire on it.
        "outage" => {
            let shape = Shape {
                seconds: 150,
                outage: Some((30, 60)),
                ..Shape::page()
            };
            for provider in ["nox", "tor-js", "nym"] {
                for setup in ["current", "simple"] {
                    cells.push(cell(
                        "outage",
                        provider,
                        setup,
                        Engine::Chrome,
                        &shape,
                        0.45,
                        samples,
                    ));
                }
            }
        }
        // More groups than the budget.
        "budget" => {
            let shape = Shape {
                seconds: 120,
                extra_groups: 1,
                max_workers: 2,
                spare: 0,
                ..Shape::page()
            };
            for provider in ["nox", "nym"] {
                cells.push(cell(
                    "budget",
                    provider,
                    "current",
                    Engine::Chrome,
                    &shape,
                    if provider == "nym" { 0.6 } else { 0.9 },
                    samples,
                ));
            }
        }
        // Past the idle closes, then steady.
        "long" => {
            let gaps = Shape {
                seconds: 600,
                gap: 150,
                ..Shape::page()
            };
            let steady = Shape {
                seconds: 600,
                gap: 30,
                ..Shape::page()
            };
            for provider in ["nox", "tor-js", "nym"] {
                let (low, high) = if provider == "nym" {
                    (0.4, 0.8)
                } else {
                    (0.9, 0.9)
                };
                cells.push(cell(
                    "long-gaps",
                    provider,
                    "current",
                    Engine::Chrome,
                    &gaps,
                    low,
                    samples,
                ));
                cells.push(cell(
                    "long-steady",
                    provider,
                    "current",
                    Engine::Chrome,
                    &steady,
                    high,
                    samples,
                ));
            }
        }
        // 30 chain reads per burst, Nox's exit tunnels at the frontend's 10 s.
        "nox-burst" => {
            let shape = Shape {
                seconds: 45,
                rpc_calls: 30,
                open_ms: Some(10_000),
                ..Shape::page()
            };
            for engine in engines {
                cells.push(cell(
                    "nox-burst",
                    "nox",
                    "current",
                    engine,
                    &shape,
                    0.9,
                    samples,
                ));
            }
        }
        // One page-shaped sample per provider, to set against page loads.
        "sample" => {
            let shape = Shape {
                seconds: 1,
                ..Shape::page()
            };
            for provider in ["nox", "tor-js", "nym"] {
                cells.push(cell(
                    "sample",
                    provider,
                    "current",
                    Engine::Chrome,
                    &shape,
                    0.0,
                    samples,
                ));
            }
        }
        other => return Err(format!("unknown preset {other}")),
    }
    Ok(cells)
}

/// A known-good load per provider before anything else. A machine or a browser
/// that can't run the bench reports that, and a provider whose network is down
/// loses its cells at the cost of one load, without blaming the app.
fn setup_check(env: &Env, plan: &Plan) -> (Vec<Outcome>, Vec<String>) {
    let Some(base) = plan.base.as_deref() else {
        return (Vec::new(), plan.providers.clone());
    };
    let checks: Vec<(String, Outcome)> = std::thread::scope(|scope| {
        let running: Vec<_> = plan
            .providers
            .iter()
            .map(|provider| {
                let provider = provider.as_str();
                scope.spawn(move || {
                    let began = Instant::now();
                    let deadline = load_deadline(provider);
                    let spec = load::Spec {
                        engine: Engine::Chrome,
                        binary: None,
                        origin: base,
                        config: &env.config,
                        provider,
                        deadline,
                        capture: false,
                        throttle: None,
                    };
                    let (verdict, reason) = match load::run(&spec) {
                        Ok(load) => match load.full_s {
                            Some(full) => {
                                (Verdict::Pass, format!("filled on Chrome in {full:.1} s"))
                            }
                            None => {
                                let why = if load::gateway_failed(&load.console) {
                                    "its gateway didn't connect".to_owned()
                                } else {
                                    format!("no APYs showed in {} s", deadline.as_secs())
                                };
                                (
                                    Verdict::BenchBroken,
                                    format!("{why}, so its cells didn't run"),
                                )
                            }
                        },
                        Err(error) => (Verdict::BenchBroken, error),
                    };
                    let outcome = Outcome {
                        lane: "setup".into(),
                        cell: format!("known-good load {provider}"),
                        verdict,
                        reason,
                        wall_s: began.elapsed().as_secs_f64(),
                    };
                    (provider.to_owned(), outcome)
                })
            })
            .collect();
        running
            .into_iter()
            .filter_map(|thread| thread.join().ok())
            .collect()
    });
    let live = checks
        .iter()
        .filter(|(_, outcome)| outcome.verdict == Verdict::Pass)
        .map(|(provider, _)| provider.clone())
        .collect();
    (
        checks.into_iter().map(|(_, outcome)| outcome).collect(),
        live,
    )
}

fn has(live: &[String], provider: &str) -> bool {
    live.iter().any(|name| name == provider)
}

/// Adds a finished lane's outcomes. The lane runs before this takes the lock, so
/// lanes in a stage overlap.
fn add(outcomes: &Mutex<Vec<Outcome>>, more: Vec<Outcome>) {
    outcomes.lock().unwrap().extend(more);
}

fn per_change(env: &Env, plan: &Plan, live: &[String], outcomes: &Mutex<Vec<Outcome>>) {
    let desktop = [Engine::Chrome, Engine::Firefox];
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let lane = e2e::Plan {
                engines: desktop.to_vec(),
                providers: live.to_vec(),
                origin: plan.tip.clone(),
                deadline: E2E_DEADLINE,
            };
            add(outcomes, e2e::run(env, &lane));
        });
        scope.spawn(|| {
            let lane = explore::Plan {
                engines: vec![Engine::Chrome],
                providers: live.to_vec(),
                samples: 4,
                origin: plan.tip.clone(),
                build: "tip".into(),
            };
            add(outcomes, explore::run(env, &lane));
        });
        scope.spawn(|| {
            // Nym on Firefox takes the most time of any cell, so it waits for a release.
            let lane = explore::Plan {
                engines: vec![Engine::Firefox],
                providers: live.iter().filter(|p| *p != "nym").cloned().collect(),
                samples: 4,
                origin: plan.tip.clone(),
                build: "tip".into(),
            };
            add(outcomes, explore::run(env, &lane));
        });
        if let Some(base) = &plan.base {
            scope.spawn(|| {
                let lane = compare::Plan {
                    engines: vec![Engine::Chrome],
                    providers: live.to_vec(),
                    pairs: 8,
                    base: base.clone(),
                    tip: plan.tip.clone(),
                };
                add(outcomes, compare::run(env, &lane));
            });
        }
    });
}

fn release_desktop(env: &Env, plan: &Plan, live: &[String], outcomes: &Mutex<Vec<Outcome>>) {
    let desktop = [Engine::Chrome, Engine::Firefox];
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let lane = e2e::Plan {
                engines: desktop.to_vec(),
                providers: live.to_vec(),
                origin: plan.tip.clone(),
                deadline: E2E_DEADLINE,
            };
            add(outcomes, e2e::run(env, &lane));
        });
        scope.spawn(|| {
            let lane = explore::Plan {
                engines: desktop.to_vec(),
                providers: live.to_vec(),
                samples: 8,
                origin: plan.tip.clone(),
                build: "tip".into(),
            };
            add(outcomes, explore::run(env, &lane));
        });
        if let Some(base) = &plan.base {
            scope.spawn(|| {
                let lane = compare::Plan {
                    engines: desktop.to_vec(),
                    providers: live.to_vec(),
                    pairs: 8,
                    base: base.clone(),
                    tip: plan.tip.clone(),
                };
                add(outcomes, compare::run(env, &lane));
            });
        }
        scope.spawn(|| {
            if !has(live, "tor-js") {
                return;
            }
            let lane = two_tab::Plan {
                engines: desktop.to_vec(),
                origin: plan.tip.clone(),
                hold: Duration::from_secs(20),
            };
            add(outcomes, two_tab::run(env, &lane));
        });
    });
}

/// The phones run one page each, so these run after the desktop stage. A cell
/// waiting for its device would otherwise hold a provider's slot.
fn release_devices(env: &Env, plan: &Plan, live: &[String], outcomes: &Mutex<Vec<Outcome>>) {
    let engines = [Engine::IosSafari, Engine::AndroidChrome];
    let lane = e2e::Plan {
        engines: engines.to_vec(),
        providers: live.to_vec(),
        origin: plan.tip.clone(),
        deadline: E2E_DEADLINE,
    };
    add(outcomes, e2e::run(env, &lane));
    let lane = explore::Plan {
        engines: engines.to_vec(),
        providers: live.to_vec(),
        samples: 1,
        origin: plan.tip.clone(),
        build: "tip".into(),
    };
    add(outcomes, explore::run(env, &lane));
    // The native screens post to the port the iOS Safari cells used, so they follow them.
    if plan.native {
        let mut out = native::ios_checks(env, 1);
        out.extend(native::android_checks(env, 1));
        out.push(native::android_explore(env, Duration::from_secs(240)));
        add(outcomes, out);
    }
}

fn release_windows(env: &Env, plan: &Plan, live: &[String], outcomes: &Mutex<Vec<Outcome>>) {
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let mut cells = Vec::new();
            // Longest first, so the short windows fill in around them.
            for (name, samples) in [
                ("long", 1),
                ("gateway", 4),
                ("outage", 2),
                ("budget", 2),
                ("partition", 2),
                ("nox-burst", 3),
            ] {
                if let Ok(found) = preset(name, samples) {
                    cells.extend(found.into_iter().filter(|cell| has(live, &cell.provider)));
                }
            }
            add(outcomes, transport::run(env, &plan.harness, &cells));
        });
        scope.spawn(|| {
            if !has(live, "tor-js") {
                return;
            }
            let lane = app_drop::Plan {
                engines: vec![Engine::Chrome],
                samples: 4,
                origin: plan.tip.clone(),
                warm: 30,
                down: 150,
                after: 90,
                mode: DropMode::Restart,
            };
            add(outcomes, app_drop::run(env, &lane));
        });
        scope.spawn(|| {
            if !has(live, "nox") {
                return;
            }
            let lane = feed::Plan {
                engine: Engine::Chrome,
                binary: None,
                provider: "nox".into(),
                samples: 4,
                deadline: Duration::from_secs(240),
                throttle: Some(80.0),
                origin: plan.tip.clone(),
            };
            add(outcomes, vec![feed::run(env, &lane)]);
        });
        scope.spawn(|| {
            if !plan.native || plan.skip_devices {
                return;
            }
            let thirty = native::android_drop(env, 30, plan.allow_shared);
            add(outcomes, vec![thirty]);
            let long = native::android_drop(env, 150, plan.allow_shared);
            add(outcomes, vec![long]);
        });
    });
}

pub fn run(env: &Env, plan: &Plan) -> Vec<Outcome> {
    let (setup, live) = setup_check(env, plan);
    if live.is_empty() {
        return setup;
    }
    let outcomes = Mutex::new(setup);
    if plan.release {
        release_desktop(env, plan, &live, &outcomes);
        if !plan.skip_devices {
            release_devices(env, plan, &live, &outcomes);
        }
        release_windows(env, plan, &live, &outcomes);
    } else {
        per_change(env, plan, &live, &outcomes);
    }
    outcomes.into_inner().unwrap()
}
