//! The app's own path under a gateway drop, including its key move, on tor-js. The
//! check screen sends a call every 5 s through the app's Tor fetch, and a relay
//! that this sample owns cuts its gateway.

use crate::browser::{Browser, Engine};
use crate::env::{Env, Keyed};
use crate::js;
use crate::relay::{DropMode, Relay};
use crate::verdict::{Outcome, Verdict};
use serde_json::{Value, json};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub struct Plan {
    pub engines: Vec<Engine>,
    pub samples: usize,
    pub origin: String,
    pub warm: u64,
    pub down: u64,
    pub after: u64,
    pub mode: DropMode,
}

/// A run read from the screen's report.
#[derive(Debug, PartialEq, Default)]
pub struct Phases {
    pub before: (u64, u64),
    pub during: (u64, u64),
    pub after: (u64, u64),
    pub first_after_s: Option<f64>,
    pub errors: Vec<String>,
}

pub fn phases(calls: &[Value], down_s: f64, up_s: f64) -> Phases {
    let mut out = Phases::default();
    for call in calls {
        let sent = call["sent"].as_f64().unwrap_or(0.0) / 1000.0;
        let ended = sent + call["ms"].as_f64().unwrap_or(0.0) / 1000.0;
        let ok = call["ok"] == true;
        let phase = if sent < down_s {
            &mut out.before
        } else if sent < up_s {
            &mut out.during
        } else {
            &mut out.after
        };
        phase.1 += 1;
        if ok {
            phase.0 += 1;
            if ended >= up_s {
                let since = ended - up_s;
                out.first_after_s = Some(out.first_after_s.map_or(since, |f: f64| f.min(since)));
            }
        } else if sent >= up_s
            && let Some(error) = call["error"].as_str()
        {
            out.errors.push(error.chars().take(120).collect());
        }
    }
    out
}

/// Passes when the app answers again within a minute and keeps answering.
pub fn verdict(runs: &[Phases], broken: usize) -> (Verdict, String) {
    if runs.is_empty() || broken > runs.len() {
        return (Verdict::BenchBroken, format!("{broken} runs could not run"));
    }
    let after: u64 = runs.iter().map(|r| r.after.1).sum();
    let good: u64 = runs.iter().map(|r| r.after.0).sum();
    let mut firsts: Vec<f64> = runs.iter().filter_map(|r| r.first_after_s).collect();
    firsts.sort_by(f64::total_cmp);
    let stuck = runs.len() - firsts.len();
    let mut errors: Vec<&String> = runs.iter().flat_map(|r| &r.errors).collect();
    errors.sort();
    errors.dedup();
    let reason = format!(
        "{} runs, broken {broken}: after the drop {good}/{after}, first answer best {:.1} s worst {:.1} s, {stuck} never answered; errors {errors:?}",
        runs.len(),
        firsts.first().copied().unwrap_or(f64::NAN),
        firsts.last().copied().unwrap_or(f64::NAN),
    );
    let share = if after == 0 {
        0.0
    } else {
        good as f64 / after as f64
    };
    if after == 0 {
        return (Verdict::BenchBroken, reason);
    }
    let slow = firsts.last().is_none_or(|worst| *worst > 60.0);
    if stuck > 0 || slow || share < 0.9 {
        return (Verdict::Fail, reason);
    }
    (Verdict::Pass, reason)
}

fn one(env: &Env, plan: &Plan, engine: Engine) -> Result<(Value, f64, f64), String> {
    let relay = Relay::start(&env.config.gateway)?;
    let browser = Browser::launch(engine)?;
    let result = (|| {
        let page = browser.new_page(
            &env.config.preload_with_gateway("tor-js", &relay.address),
            false,
        )?;
        let total = plan.warm + plan.down + plan.after;
        page.navigate(&format!("{}/anon-rpc-e2e?drop={total}", plan.origin))?;
        // The screen's calls count from its start, a little after this clock, so a
        // first answer after the drop reads early by that much.
        let t0 = Instant::now();
        std::thread::sleep(Duration::from_secs(plan.warm));
        relay.drop_now(plan.mode);
        let down_s = t0.elapsed().as_secs_f64();
        std::thread::sleep(Duration::from_secs(plan.down));
        relay.restore();
        let up_s = t0.elapsed().as_secs_f64();
        let limit = Duration::from_secs(total + 120);
        loop {
            if let Ok(Value::String(text)) = page.eval(js::E2E_RESULT) {
                let report: Value =
                    serde_json::from_str(&text).map_err(|e| format!("report isn't JSON: {e}"))?;
                if report["drop"] != true {
                    return Err(format!(
                        "not a drop report: {}",
                        text.chars().take(200).collect::<String>()
                    ));
                }
                if relay.counts().1 == 0 {
                    return Err("the gateway fault dropped no packets".to_owned());
                }
                return Ok((report, down_s, up_s));
            }
            if t0.elapsed() > limit {
                return Err("no report".to_owned());
            }
            std::thread::sleep(Duration::from_millis(500));
        }
    })();
    browser.close();
    result
}

pub fn run(env: &Env, plan: &Plan) -> Vec<Outcome> {
    crate::browser::LOOPBACK_ICE.store(true, std::sync::atomic::Ordering::SeqCst);
    let began = Instant::now();
    let runs: Mutex<Vec<(Engine, Result<Phases, String>)>> = Mutex::new(Vec::new());
    let mut tasks: Vec<Keyed<'_>> = Vec::new();
    for sample in 0..plan.samples {
        for &engine in &plan.engines {
            let runs = &runs;
            tasks.push(Keyed { key: "tor-js".to_owned(), run: Box::new(move || {
                let result = one(env, plan, engine);
                let read: Result<Phases, String> = match &result {
                    Ok((report, down, up)) => {
                        let calls = report["calls"].as_array().map_or(&[][..], Vec::as_slice);
                        Ok(phases(calls, *down, *up))
                    }
                    Err(error) => Err(error.clone()),
                };
                let line = match (&result, &read) {
                    (Ok((report, down, up)), Ok(p)) => json!({ "at": crate::env::unix_now(), "engine": engine.name(), "sample": sample, "down_s": down, "up_s": up, "before": p.before, "during": p.during, "after": p.after, "first_after_s": p.first_after_s, "errors": p.errors, "report": report }),
                    _ => json!({ "at": crate::env::unix_now(), "engine": engine.name(), "sample": sample, "error": read.as_ref().err() }),
                };
                env.record("app-drop", &line);
                runs.lock().unwrap().push((engine, read));
            }) });
        }
    }
    env.slots.run(&|_| plan.samples.max(1), tasks);
    let runs = runs.into_inner().unwrap();
    plan.engines
        .iter()
        .map(|&engine| {
            let mine: Vec<&Result<Phases, String>> = runs
                .iter()
                .filter(|(e, _)| *e == engine)
                .map(|(_, r)| r)
                .collect();
            let good: Vec<Phases> = mine
                .iter()
                .filter_map(|r| r.as_ref().ok())
                .map(|p| Phases {
                    before: p.before,
                    during: p.during,
                    after: p.after,
                    first_after_s: p.first_after_s,
                    errors: p.errors.clone(),
                })
                .collect();
            let (verdict, reason) = verdict(&good, mine.len() - good.len());
            Outcome {
                lane: "app-drop".into(),
                cell: format!("tor-js {} {} s", engine.name(), plan.down),
                verdict,
                reason,
                wall_s: began.elapsed().as_secs_f64(),
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn calls() -> Vec<Value> {
        // As the screen reports them on the 2026-11-05 native lane.
        vec![
            json!({"sent":0,"ms":6082,"ok":true}),
            json!({"sent":5017,"ms":1299,"ok":true}),
            json!({"sent":60083,"ms":60000,"ok":false,"error":"The operation was aborted"}),
            json!({"sent":205000,"ms":8400,"ok":true}),
            json!({"sent":215000,"ms":400,"ok":true}),
            json!({"sent":220000,"ms":1000,"ok":false,"error":"TorAccessFailed"}),
        ]
    }

    #[test]
    fn sorts_calls_by_when_they_were_sent() {
        let read = phases(&calls(), 60.0, 210.0);
        assert_eq!(read.before, (2, 2));
        assert_eq!(read.during, (1, 2));
        assert_eq!(read.after, (1, 2));
        assert!((read.first_after_s.unwrap() - 3.4).abs() < 1e-6);
        assert_eq!(read.errors, vec!["TorAccessFailed".to_owned()]);
    }

    #[test]
    fn a_run_that_never_answers_fails() {
        let good = Phases {
            after: (10, 10),
            first_after_s: Some(3.0),
            ..Phases::default()
        };
        let stuck = Phases {
            after: (0, 18),
            ..Phases::default()
        };
        assert_eq!(verdict(&[good], 0).0, Verdict::Pass);
        assert_eq!(verdict(&[stuck], 0).0, Verdict::Fail);
        assert_eq!(verdict(&[], 2).0, Verdict::BenchBroken);
    }

    #[test]
    fn most_runs_missing_is_broken() {
        let good = Phases {
            after: (10, 10),
            first_after_s: Some(3.0),
            ..Phases::default()
        };
        assert_eq!(verdict(&[good], 2).0, Verdict::BenchBroken);
    }
}
