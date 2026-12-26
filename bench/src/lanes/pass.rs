use super::{
    app_drop, compare, e2e, explore, feed, load, load_deadline, native, transport, two_tab,
};
use crate::browser::Engine;
use crate::env::{Env, owned};
use crate::relay::DropMode;
use crate::verdict::{Outcome, Verdict};
use std::sync::mpsc::SyncSender;
use std::time::{Duration, Instant};
use transport::{Cell, Shape};

const E2E_DEADLINE: Duration = Duration::from_secs(240);
const DESKTOP: [Engine; 2] = [Engine::Chrome, Engine::Firefox];
const DEVICES: [Engine; 2] = [Engine::IosSafari, Engine::AndroidChrome];
const PER_CHANGE_EXPLORE_SAMPLES: usize = 4;
const RELEASE_EXPLORE_SAMPLES: usize = 8;
const DEVICE_EXPLORE_SAMPLES: usize = 1;
const COMPARE_PAIRS: usize = 8;
const TWO_TAB_HOLD: Duration = Duration::from_secs(20);
const NATIVE_RUNS: usize = 1;
const NATIVE_EXPLORE_LIMIT: Duration = Duration::from_secs(240);
const APP_DROP_SAMPLES: usize = 4;
const APP_DROP_WARM_S: u64 = 30;
const APP_DROP_DOWN_S: u64 = 150;
const APP_DROP_AFTER_S: u64 = 90;
const FEED_SAMPLES: usize = 4;
const FEED_DEADLINE: Duration = Duration::from_secs(240);
const FEED_THROTTLE_RATE: f64 = 80.0;
const ANDROID_DROPS_S: [u64; 2] = [30, 150];
const RELEASE_WINDOWS_LONGEST_FIRST: [(&str, usize); 6] = [
    ("long", 1),
    ("gateway", 4),
    ("outage", 2),
    ("budget", 2),
    ("partition", 2),
    ("nox-burst", 3),
];

#[expect(
    clippy::struct_excessive_bools,
    reason = "each flag is an independent command-line switch that main.rs sets"
)]
pub struct Plan {
    pub release: bool,
    pub tip: String,
    pub base: Option<String>,
    pub harness: String,
    pub allow_shared: bool,
    pub providers: Vec<String>,
    pub native: bool,
    pub skip_devices: bool,
}

struct PresetRow {
    preset: &'static str,
    name: &'static str,
    providers: &'static [&'static str],
    setups: &'static [&'static str],
    engines: &'static [Engine],
    shape: Shape,
    min_answered: f64,
    min_answered_nym: f64,
}

const ALL_PROVIDERS: &[&str] = &["nox", "tor-js", "nym"];
const BOTH_SETUPS: &[&str] = &["current", "simple"];
const CURRENT: &[&str] = &["current"];
const CHROME: &[Engine] = &[Engine::Chrome];
const RELAYED: &[Engine] = CHROME;

const PRESETS: [PresetRow; 8] = [
    PresetRow {
        preset: "gateway",
        name: "gateway",
        providers: &["tor-js"],
        setups: BOTH_SETUPS,
        engines: RELAYED,
        shape: Shape {
            seconds: 270,
            gateway: Some((30, 150, DropMode::Restart)),
            ..Shape::PAGE
        },
        min_answered: 0.85,
        min_answered_nym: 0.85,
    },
    PresetRow {
        preset: "partition",
        name: "partition",
        providers: &["tor-js"],
        setups: BOTH_SETUPS,
        engines: RELAYED,
        shape: Shape {
            seconds: 120,
            gateway: Some((30, 30, DropMode::Partition)),
            ..Shape::PAGE
        },
        min_answered: 0.85,
        min_answered_nym: 0.85,
    },
    PresetRow {
        preset: "outage",
        name: "outage",
        providers: ALL_PROVIDERS,
        setups: BOTH_SETUPS,
        engines: CHROME,
        shape: Shape {
            seconds: 150,
            outage: Some((30, 60)),
            ..Shape::PAGE
        },
        min_answered: 0.45,
        min_answered_nym: 0.45,
    },
    PresetRow {
        preset: "budget",
        name: "budget",
        providers: &["nox", "nym"],
        setups: CURRENT,
        engines: CHROME,
        shape: Shape {
            seconds: 120,
            extra_groups: 1,
            max_workers: 2,
            spare: 0,
            ..Shape::PAGE
        },
        min_answered: 0.9,
        min_answered_nym: 0.6,
    },
    PresetRow {
        preset: "long",
        name: "long-gaps",
        providers: ALL_PROVIDERS,
        setups: CURRENT,
        engines: CHROME,
        shape: Shape {
            seconds: 600,
            gap: 150,
            ..Shape::PAGE
        },
        min_answered: 0.9,
        min_answered_nym: 0.4,
    },
    PresetRow {
        preset: "long",
        name: "long-steady",
        providers: ALL_PROVIDERS,
        setups: CURRENT,
        engines: CHROME,
        shape: Shape {
            seconds: 600,
            gap: 30,
            ..Shape::PAGE
        },
        min_answered: 0.9,
        min_answered_nym: 0.8,
    },
    PresetRow {
        preset: "nox-burst",
        name: "nox-burst",
        providers: &["nox"],
        setups: CURRENT,
        engines: &DESKTOP,
        shape: Shape {
            seconds: 45,
            rpc_calls: 30,
            open_ms: Some(10_000),
            ..Shape::PAGE
        },
        min_answered: 0.9,
        min_answered_nym: 0.9,
    },
    PresetRow {
        preset: "sample",
        name: "sample",
        providers: ALL_PROVIDERS,
        setups: CURRENT,
        engines: CHROME,
        shape: Shape {
            seconds: 1,
            ..Shape::PAGE
        },
        min_answered: 0.0,
        min_answered_nym: 0.0,
    },
];

fn cell(row: &PresetRow, provider: &str, setup: &str, engine: Engine, samples: usize) -> Cell {
    Cell {
        name: format!("{} {provider} {setup} {}", row.name, engine.name()),
        provider: provider.to_owned(),
        setup: setup.to_owned(),
        engine,
        shape: row.shape.clone(),
        min_answered: if provider == "nym" {
            row.min_answered_nym
        } else {
            row.min_answered
        },
        samples,
    }
}

pub fn preset(name: &str, samples: usize) -> Result<Vec<Cell>, String> {
    let rows: Vec<&PresetRow> = PRESETS.iter().filter(|row| row.preset == name).collect();
    let Some(first) = rows.first() else {
        return Err(format!("unknown preset {name}"));
    };
    let mut cells = Vec::new();
    for provider in first.providers {
        for row in &rows {
            for &engine in row.engines {
                for setup in row.setups {
                    cells.push(cell(row, provider, setup, engine, samples));
                }
            }
        }
    }
    Ok(cells)
}

fn known_good(env: &Env, base: &str, provider: &str) -> Outcome {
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
        Ok(load) => {
            if let Some(full) = load.full_s {
                (Verdict::Pass, format!("filled on Chrome in {full:.1} s"))
            } else {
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
        }
        Err(error) => (Verdict::BenchBroken, error),
    };
    Outcome {
        lane: "setup".into(),
        cell: format!("known-good load {provider}"),
        verdict,
        reason,
        wall_s: began.elapsed().as_secs_f64(),
    }
}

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
                scope.spawn(move || (provider.to_owned(), known_good(env, base, provider)))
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

type Outcomes = SyncSender<Vec<Outcome>>;

fn add(outcomes: &Outcomes, more: Vec<Outcome>) {
    let _ = outcomes.send(more);
}

fn per_change(env: &Env, plan: &Plan, live: &[String], outcomes: &Outcomes) {
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let lane = e2e::Plan {
                engines: DESKTOP.to_vec(),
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
                samples: PER_CHANGE_EXPLORE_SAMPLES,
                origin: plan.tip.clone(),
                build: "tip".into(),
            };
            add(outcomes, explore::run(env, &lane));
        });
        scope.spawn(|| {
            let lane = explore::Plan {
                engines: vec![Engine::Firefox],
                providers: live.iter().filter(|p| *p != "nym").cloned().collect(),
                samples: PER_CHANGE_EXPLORE_SAMPLES,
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
                    pairs: COMPARE_PAIRS,
                    base: base.clone(),
                    tip: plan.tip.clone(),
                    throttle: None,
                };
                add(outcomes, compare::run(env, &lane));
            });
        }
    });
}

fn release_desktop(env: &Env, plan: &Plan, live: &[String], outcomes: &Outcomes) {
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let lane = e2e::Plan {
                engines: DESKTOP.to_vec(),
                providers: live.to_vec(),
                origin: plan.tip.clone(),
                deadline: E2E_DEADLINE,
            };
            add(outcomes, e2e::run(env, &lane));
        });
        scope.spawn(|| {
            let lane = explore::Plan {
                engines: DESKTOP.to_vec(),
                providers: live.to_vec(),
                samples: RELEASE_EXPLORE_SAMPLES,
                origin: plan.tip.clone(),
                build: "tip".into(),
            };
            add(outcomes, explore::run(env, &lane));
        });
        if let Some(base) = &plan.base {
            scope.spawn(|| {
                let lane = compare::Plan {
                    engines: DESKTOP.to_vec(),
                    providers: live.to_vec(),
                    pairs: COMPARE_PAIRS,
                    base: base.clone(),
                    tip: plan.tip.clone(),
                    throttle: None,
                };
                add(outcomes, compare::run(env, &lane));
            });
        }
        scope.spawn(|| {
            if !has(live, "tor-js") {
                return;
            }
            let lane = two_tab::Plan {
                engines: DESKTOP.to_vec(),
                origin: plan.tip.clone(),
                hold: TWO_TAB_HOLD,
            };
            add(outcomes, two_tab::run(env, &lane));
        });
    });
}

fn release_devices(env: &Env, plan: &Plan, live: &[String], outcomes: &Outcomes) {
    let lane = e2e::Plan {
        engines: DEVICES.to_vec(),
        providers: live.to_vec(),
        origin: plan.tip.clone(),
        deadline: E2E_DEADLINE,
    };
    add(outcomes, e2e::run(env, &lane));
    let lane = explore::Plan {
        engines: DEVICES.to_vec(),
        providers: live.to_vec(),
        samples: DEVICE_EXPLORE_SAMPLES,
        origin: plan.tip.clone(),
        build: "tip".into(),
    };
    add(outcomes, explore::run(env, &lane));
    if plan.native {
        let mut out = native::ios_checks(env, NATIVE_RUNS);
        out.extend(native::android_checks(env, NATIVE_RUNS));
        out.push(native::android_explore(env, NATIVE_EXPLORE_LIMIT));
        add(outcomes, out);
    }
}

fn release_windows(env: &Env, plan: &Plan, live: &[String], outcomes: &Outcomes) {
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let mut cells = Vec::new();
            for (name, samples) in RELEASE_WINDOWS_LONGEST_FIRST {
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
                samples: APP_DROP_SAMPLES,
                origin: plan.tip.clone(),
                warm: APP_DROP_WARM_S,
                down: APP_DROP_DOWN_S,
                after: APP_DROP_AFTER_S,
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
                samples: FEED_SAMPLES,
                deadline: FEED_DEADLINE,
                throttle: Some(FEED_THROTTLE_RATE),
                origin: plan.tip.clone(),
            };
            add(outcomes, vec![feed::run(env, &lane)]);
        });
        scope.spawn(|| {
            if !plan.native || plan.skip_devices {
                return;
            }
            for down_s in ANDROID_DROPS_S {
                add(
                    outcomes,
                    vec![native::android_drop(env, down_s, plan.allow_shared)],
                );
            }
        });
    });
}

pub fn run(env: &Env, plan: &Plan) -> Vec<Outcome> {
    let (setup, live) = setup_check(env, plan);
    if live.is_empty() {
        return setup;
    }
    owned(setup, Vec::extend, |outcomes| {
        if plan.release {
            release_desktop(env, plan, &live, outcomes);
            if !plan.skip_devices {
                release_devices(env, plan, &live, outcomes);
            }
            release_windows(env, plan, &live, outcomes);
        } else {
            per_change(env, plan, &live, outcomes);
        }
    })
}
