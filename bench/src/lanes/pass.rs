use super::transport;
use crate::browser::Engine;
use crate::relay::DropMode;
use transport::{Cell, Shape};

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
