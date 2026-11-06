//! `anon-rpc-bench`: see `README.md`.

mod browser;
mod busy;
mod config;
mod conn;
mod env;
mod js;
mod lanes;
mod plan;
mod record;
mod relay;
mod serve;
mod stats;
mod verdict;
mod ws;

use browser::Engine;
use config::Frontend;
use env::Env;
use lanes::pass::preset;
use relay::DropMode;
use serde_json::json;
use serve::{Site, serve};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use verdict::Outcome;

const USAGE: &str = "usage: anon-rpc-bench <lane> --out DIR [options]

lanes:
  pass --kind per-change|release --tip SITE --frontend DIR [--base SITE] [--repo DIR] [--providers ...] [--skip-devices]
  explore --site SITE [--providers ...] [--engines ...] [--samples N]
  e2e --site SITE [--providers ...] [--engines ...]
  compare --base SITE --tip SITE [--providers ...] [--engines ...] [--pairs N]
  two-tab --site SITE [--engines ...]
  feed --site SITE [--provider P] [--engine E] [--binary PATH] [--throttle N] [--samples N] [--deadline S]
  transport --frontend DIR --preset NAME [--providers ...] [--engines ...] [--samples N]
  app-drop --site SITE [--engines ...] [--samples N] [--down S] [--after S]
  target --site SITE --provider P --engine E --target R --failures N --deadline S [--at-once N] [--loads N]
  arti --samples N --at-once N [--rounds N] (needs --features arti)
  native --checks ios|android|all [--runs N]; --explore; --drop S [--allow-shared]
  summarize --in FILE --by a,b

common: --config FILE (default the built-in bench/frontend.json), --out DIR, --at-once N (samples running in all, default 10)
exit: 0 pass, 1 fail, 2 bench-broken";

struct Args(Vec<String>);

impl Args {
    fn get(&self, name: &str) -> Option<String> {
        let flag = format!("--{name}");
        self.0
            .iter()
            .position(|a| *a == flag)
            .and_then(|at| self.0.get(at + 1).cloned())
    }

    fn has(&self, name: &str) -> bool {
        let flag = format!("--{name}");
        self.0.contains(&flag)
    }

    fn need(&self, name: &str) -> Result<String, String> {
        self.get(name)
            .ok_or_else(|| format!("--{name} is required"))
    }

    fn num<T: std::str::FromStr>(&self, name: &str, fallback: T) -> Result<T, String> {
        match self.get(name) {
            Some(text) => text
                .parse()
                .map_err(|_| format!("--{name}: bad number {text}")),
            None => Ok(fallback),
        }
    }

    fn list(&self, name: &str, fallback: &str) -> Vec<String> {
        self.get(name)
            .unwrap_or_else(|| fallback.to_owned())
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect()
    }

    fn engines(&self, fallback: &str) -> Result<Vec<Engine>, String> {
        self.list("engines", fallback)
            .iter()
            .map(|e| Engine::parse(e))
            .collect()
    }

    fn env(&self) -> Result<Env, String> {
        let config = match self.get("config") {
            Some(path) => Frontend::read(Path::new(&path))?,
            None => Frontend::built_in()?,
        };
        Env::new(
            config,
            PathBuf::from(self.need("out")?),
            self.num("at-once", 10)?,
        )
    }
}

fn site(path: &str) -> Result<String, String> {
    serve(
        Site {
            dir: Some(PathBuf::from(path)),
            ..Site::default()
        },
        0,
    )
}

/// Writes what the run ran on, before the first sample.
fn manifest(env: &Env, args: &Args, lane: &str) {
    let cwd = std::env::current_dir().unwrap_or_default();
    let repo = args.get("repo").map_or(cwd, PathBuf::from);
    let frontend = args.get("frontend").map(PathBuf::from);
    env.record(
        "manifest",
        &json!({
            "at": env::unix_now(), "lane": lane, "args": args.0,
            "repo": record::commit(&repo),
            "frontend": frontend.as_deref().map(record::commit),
            "tarballs": frontend.as_deref().map(record::tarballs),
            "browsers": record::browsers(),
        }),
    );
}

fn finish(env: &Env, lane: &str, began: Instant, outcomes: &[Outcome]) -> i32 {
    for outcome in outcomes {
        env.record("verdicts", &outcome.to_json());
    }
    print!("{}", verdict::table(outcomes));
    let code = verdict::exit_code(outcomes);
    println!(
        "{lane}: exit {code}, {:.1} min, busy cores {:.1}",
        began.elapsed().as_secs_f64() / 60.0,
        env.busy.since(began).unwrap_or(f64::NAN)
    );
    code
}

fn host_js(frontend: &str) -> PathBuf {
    Path::new(frontend).join("node_modules/@0xbow/anon-rpc-rs-browser-harness/dist/host.js")
}

fn dispatch(args: &Args) -> Result<i32, String> {
    let lane = args.0.first().map(String::as_str).unwrap_or("");
    let began = Instant::now();
    let providers = args.list("providers", "nox,tor-js,nym");
    match lane {
        "summarize" => {
            let text = std::fs::read_to_string(args.need("in")?).map_err(|e| e.to_string())?;
            print!(
                "{}",
                stats::summarize(
                    &text,
                    &args
                        .list("by", "provider")
                        .iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>()
                )
            );
            Ok(0)
        }
        "pass" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let serve_site = |path: &str| site(path);
            let plan = lanes::pass::Plan {
                release: match args.need("kind")?.as_str() {
                    "per-change" => false,
                    "release" => true,
                    other => return Err(format!("unknown kind {other}")),
                },
                tip: serve_site(&args.need("tip")?)?,
                base: args.get("base").map(|b| serve_site(&b)).transpose()?,
                harness: lanes::transport::harness_site(&host_js(&args.need("frontend")?))?,
                allow_shared: args.has("allow-shared"),
                native: !args.has("providers"),
                skip_devices: args.has("skip-devices"),
                providers: providers.clone(),
            };
            let outcomes = lanes::pass::run(&env, &plan);
            Ok(finish(&env, lane, began, &outcomes))
        }
        "explore" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let plan = lanes::explore::Plan {
                engines: args.engines("chrome,firefox")?,
                providers,
                samples: args.num("samples", 4)?,
                origin: site(&args.need("site")?)?,
                build: args.get("build").unwrap_or_else(|| "tip".into()),
            };
            Ok(finish(&env, lane, began, &lanes::explore::run(&env, &plan)))
        }
        "e2e" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let plan = lanes::e2e::Plan {
                engines: args.engines("chrome,firefox")?,
                providers,
                origin: site(&args.need("site")?)?,
                deadline: Duration::from_secs(args.num("deadline", 420)?),
            };
            Ok(finish(&env, lane, began, &lanes::e2e::run(&env, &plan)))
        }
        "compare" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let plan = lanes::compare::Plan {
                engines: args.engines("chrome")?,
                providers,
                pairs: args.num("pairs", 8)?,
                base: site(&args.need("base")?)?,
                tip: site(&args.need("tip")?)?,
            };
            Ok(finish(&env, lane, began, &lanes::compare::run(&env, &plan)))
        }
        "two-tab" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let plan = lanes::two_tab::Plan {
                engines: args.engines("chrome,firefox")?,
                origin: site(&args.need("site")?)?,
                hold: Duration::from_secs(args.num("hold", 20)?),
            };
            Ok(finish(&env, lane, began, &lanes::two_tab::run(&env, &plan)))
        }
        "feed" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let plan = lanes::feed::Plan {
                engine: Engine::parse(&args.get("engine").unwrap_or_else(|| "chrome".into()))?,
                binary: args.get("binary"),
                provider: args.get("provider").unwrap_or_else(|| "nox".into()),
                samples: args.num("samples", 4)?,
                deadline: Duration::from_secs(args.num("deadline", 240)?),
                throttle: args.get("throttle").and_then(|t| t.parse().ok()),
                origin: site(&args.need("site")?)?,
            };
            Ok(finish(&env, lane, began, &[lanes::feed::run(&env, &plan)]))
        }
        "transport" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let origin = lanes::transport::harness_site(&host_js(&args.need("frontend")?))?;
            let samples = args.num("samples", 2)?;
            let mut cells = Vec::new();
            for name in args.list("preset", "") {
                cells.extend(preset(&name, samples)?);
            }
            if let Some(only) = args.get("providers") {
                cells.retain(|c| only.split(',').any(|p| p == c.provider));
            }
            if let Some(only) = args.get("engines") {
                cells.retain(|c| only.split(',').any(|e| e == c.engine.name()));
            }
            Ok(finish(
                &env,
                lane,
                began,
                &lanes::transport::run(&env, &origin, &cells),
            ))
        }
        "app-drop" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let plan = lanes::app_drop::Plan {
                engines: args.engines("chrome")?,
                samples: args.num("samples", 4)?,
                origin: site(&args.need("site")?)?,
                warm: args.num("warm", 30)?,
                down: args.num("down", 150)?,
                after: args.num("after", 90)?,
                mode: if args.has("partition") {
                    DropMode::Partition
                } else {
                    DropMode::Restart
                },
            };
            Ok(finish(
                &env,
                lane,
                began,
                &lanes::app_drop::run(&env, &plan),
            ))
        }
        "target" => {
            let target: f64 = args.num("target", 0.99)?;
            if !(target > 0.0 && target < 1.0) {
                return Err(format!("--target must be between 0 and 1, not {target}"));
            }
            let env = args.env()?;
            manifest(&env, args, lane);
            let plan = lanes::target::Plan {
                engine: Engine::parse(&args.need("engine")?)?,
                provider: args.need("provider")?,
                target,
                failures: args.num("failures", 1)?,
                deadline: Duration::from_secs(args.num("deadline", 60)?),
                at_once: args.num("at-once", 4)?,
                origin: site(&args.need("site")?)?,
                build: args.get("build").unwrap_or_else(|| "tip".into()),
                loads: args.get("loads").and_then(|l| l.parse().ok()),
            };
            Ok(finish(
                &env,
                lane,
                began,
                &[lanes::target::run(&env, &plan)],
            ))
        }
        #[cfg(feature = "arti")]
        "arti" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let plan = lanes::arti::Plan {
                samples: args.num("samples", 8)?,
                at_once: args.num("at-once", 4)?,
                rounds: args.num("rounds", 3)?,
                asp: env.config.asp.clone(),
            };
            Ok(finish(&env, lane, began, &[lanes::arti::run(&env, &plan)]))
        }
        "native" => {
            let env = args.env()?;
            manifest(&env, args, lane);
            let runs = args.num("runs", 1)?;
            let mut outcomes = Vec::new();
            match args.get("checks").as_deref() {
                Some("ios") => outcomes.extend(lanes::native::ios_checks(&env, runs)),
                Some("android") => outcomes.extend(lanes::native::android_checks(&env, runs)),
                Some("all") => {
                    outcomes.extend(lanes::native::ios_checks(&env, runs));
                    outcomes.extend(lanes::native::android_checks(&env, runs));
                }
                _ => {}
            }
            if args.has("explore") {
                outcomes.push(lanes::native::android_explore(
                    &env,
                    Duration::from_secs(args.num("explore-limit", 240)?),
                ));
            }
            if let Some(down) = args.get("drop").and_then(|d| d.parse().ok()) {
                outcomes.push(lanes::native::android_drop(
                    &env,
                    down,
                    args.has("allow-shared"),
                ));
            }
            Ok(finish(&env, lane, began, &outcomes))
        }
        _ => Err(USAGE.to_owned()),
    }
}

fn main() {
    let args = Args(std::env::args().skip(1).collect());
    let result = dispatch(&args);
    browser::sweep_profiles();
    match result {
        Ok(code) => std::process::exit(code),
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(2);
        }
    }
}
