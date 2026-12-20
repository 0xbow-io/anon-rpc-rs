use super::{locked, share, taken};
use crate::browser::{Browser, Engine, Page};
use crate::env::{Env, Keyed};
use crate::js;
use crate::relay::{DropMode, Relay};
use crate::verdict::{Outcome, Verdict};
use serde_json::{Value, json};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const ANSWER_AFTER_DROP_S_MAX: f64 = 60.0;
const ANSWERED_SHARE_MIN: f64 = 0.9;
const ERROR_CHARS_MAX: usize = 120;
const REPORT_CHARS_MAX: usize = 200;
const REPORT_GRACE_S: u64 = 120;
const REPORT_POLL: Duration = Duration::from_millis(500);

pub struct Plan {
    pub engines: Vec<Engine>,
    pub samples: usize,
    pub origin: String,
    pub warm: u64,
    pub down: u64,
    pub after: u64,
    pub mode: DropMode,
}

#[derive(Debug, PartialEq, Default)]
pub struct Phases {
    pub before: (u32, u32),
    pub during: (u32, u32),
    pub after: (u32, u32),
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
            out.errors
                .push(error.chars().take(ERROR_CHARS_MAX).collect());
        }
    }
    out
}

pub fn verdict(runs: &[Phases], broken: usize) -> (Verdict, String) {
    if runs.is_empty() || broken > runs.len() {
        return (Verdict::BenchBroken, format!("{broken} runs could not run"));
    }
    let after: u32 = runs.iter().map(|r| r.after.1).sum();
    let good: u32 = runs.iter().map(|r| r.after.0).sum();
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
    if after == 0 {
        return (Verdict::BenchBroken, reason);
    }
    let slow = firsts
        .last()
        .is_none_or(|worst| *worst > ANSWER_AFTER_DROP_S_MAX);
    if stuck > 0 || slow || share(good, after) < ANSWERED_SHARE_MIN {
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
        let t0 = Instant::now();
        std::thread::sleep(Duration::from_secs(plan.warm));
        relay.drop_now(plan.mode);
        let down_s = t0.elapsed().as_secs_f64();
        std::thread::sleep(Duration::from_secs(plan.down));
        relay.restore();
        let up_s = t0.elapsed().as_secs_f64();
        let limit = Duration::from_secs(total + REPORT_GRACE_S);
        let report = wait_drop_report(&page, &relay, t0, limit)?;
        Ok((report, down_s, up_s))
    })();
    browser.close();
    result
}

fn wait_drop_report(
    page: &Page,
    relay: &Relay,
    t0: Instant,
    limit: Duration,
) -> Result<Value, String> {
    // Bound: returns once the report arrives, or with an error once `limit` passes.
    loop {
        if let Ok(Value::String(text)) = page.eval(js::E2E_RESULT) {
            let report: Value =
                serde_json::from_str(&text).map_err(|e| format!("report isn't JSON: {e}"))?;
            if report.get("drop").and_then(Value::as_bool) != Some(true) {
                return Err(format!(
                    "not a drop report: {}",
                    text.chars().take(REPORT_CHARS_MAX).collect::<String>()
                ));
            }
            if relay.counts().1 == 0 {
                return Err("the gateway fault dropped no packets".to_owned());
            }
            return Ok(report);
        }
        if t0.elapsed() > limit {
            return Err("no report".to_owned());
        }
        std::thread::sleep(REPORT_POLL);
    }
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
                locked(runs).push((engine, read));
            }) });
        }
    }
    env.slots.run(&|_| plan.samples.max(1), tasks);
    let runs = taken(runs);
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
    use serde_json::Value;

    use super::{Phases, phases, verdict};

    const FIRST_AFTER_TOLERANCE_S: f64 = 1e-6;

    fn cases<'a>(vectors: &'a Value, key: &str) -> &'a [Value] {
        let cases = vectors[key].as_array().unwrap();
        assert!(!cases.is_empty(), "app_drop.json has no {key} cases");
        cases
    }

    fn pair(value: &Value) -> (u32, u32) {
        let count = |at: usize| value[at].as_u64().map_or(0, |n| u32::try_from(n).unwrap());
        (count(0), count(1))
    }

    fn read(value: &Value) -> Phases {
        Phases {
            before: pair(&value["before"]),
            during: pair(&value["during"]),
            after: pair(&value["after"]),
            first_after_s: value["first_after_s"].as_f64(),
            errors: value["errors"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|error| error.as_str().unwrap().to_owned())
                .collect(),
        }
    }

    #[test]
    fn reads_a_drop_run() {
        let vectors: Value =
            serde_json::from_str(include_str!("../../vectors/app_drop.json")).unwrap();
        for case in cases(&vectors, "phases") {
            let (down_s, up_s) = (
                case["down_s"].as_f64().unwrap(),
                case["up_s"].as_f64().unwrap(),
            );
            let got = phases(case["calls"].as_array().unwrap(), down_s, up_s);
            let expected = read(&case["phases"]);
            let counts = |p: &Phases| (p.before, p.during, p.after);
            assert_eq!(counts(&got), counts(&expected), "{}", case["name"]);
            assert_eq!(got.errors, expected.errors, "{}", case["name"]);
            match (got.first_after_s, expected.first_after_s) {
                (Some(got_s), Some(expected_s)) => assert!(
                    (got_s - expected_s).abs() < FIRST_AFTER_TOLERANCE_S,
                    "{}: {got_s}",
                    case["name"]
                ),
                (got_s, expected_s) => assert_eq!(got_s, expected_s, "{}", case["name"]),
            }
        }
        for case in cases(&vectors, "verdict") {
            let runs: Vec<Phases> = case["runs"].as_array().unwrap().iter().map(read).collect();
            let broken = usize::try_from(case["broken"].as_u64().unwrap()).unwrap();
            let got = verdict(&runs, broken).0;
            assert_eq!(
                got.name(),
                case["verdict"].as_str().unwrap(),
                "{}",
                case["name"]
            );
        }
    }
}
