use super::{locked, taken};
use crate::browser::{Browser, Engine};
use crate::env::{Env, Keyed};
use crate::verdict::{Outcome, Verdict};
use serde_json::{Value, json};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub const STEPS: [&str; 6] = [
    "groupRpc",
    "groupHeaders",
    "groupRelayer",
    "draftRpc",
    "draftHeaders",
    "draftRelayer",
];

pub struct Plan {
    pub engines: Vec<Engine>,
    pub providers: Vec<String>,
    pub origin: String,
    pub deadline: Duration,
}

const MIN_CALLS_NOX: usize = 6;
const MIN_CALLS_TOR_JS: usize = 5;
const MIN_CALLS_OTHER: usize = 4;
const RATE_LIMITED_STATUS: u16 = 429;
const EVAL_ERRORS_MAX: u32 = 20;
const REPORT_POLL: Duration = Duration::from_millis(500);

pub fn min_calls(provider: &str) -> usize {
    match provider {
        "nox" => MIN_CALLS_NOX,
        "tor-js" => MIN_CALLS_TOR_JS,
        _ => MIN_CALLS_OTHER,
    }
}

pub fn verdict(requested: &str, report: &Value) -> (Verdict, String) {
    if let Some(error) = report["error"].as_str() {
        return (Verdict::Fail, format!("the screen reported: {error}"));
    }
    if report["torInForce"] != true {
        return (Verdict::Fail, "Tor not in force".into());
    }
    if report["provider"].as_str() != Some(requested) {
        return (
            Verdict::BenchBroken,
            format!("asked for {requested}, ran {}", report["provider"]),
        );
    }
    let mut good = 0;
    let mut failures = Vec::new();
    let mut limited = 0;
    for step in STEPS {
        let result = &report[step];
        if result.is_null() {
            return (Verdict::BenchBroken, format!("no {step} in the report"));
        }
        if result["ok"] == true {
            good += 1;
            if result["status"] == RATE_LIMITED_STATUS {
                limited += 1;
            }
        } else {
            failures.push(describe(step, result));
        }
    }
    let test = &report["test"];
    let test_ok = test["ok"] == true && test.pointer("/verdict/ok") == Some(&Value::Bool(true));
    if !test_ok {
        failures.push(describe("test", test));
    }
    let limited_note = if limited > 0 {
        format!(", {limited} answered {RATE_LIMITED_STATUS}")
    } else {
        String::new()
    };
    let failures_note = if failures.is_empty() {
        String::new()
    } else {
        format!("; {}", failures.join("; "))
    };
    let reason = format!(
        "{good}/{} calls, Test {}, {} ms{limited_note}{failures_note}",
        STEPS.len(),
        if test_ok { "ok" } else { "FAILED" },
        report["totalMs"]
    );
    let passed = test_ok && good >= min_calls(requested);
    (if passed { Verdict::Pass } else { Verdict::Fail }, reason)
}

fn describe(step: &str, result: &Value) -> String {
    let error = result["error"]
        .as_str()
        .map(str::to_owned)
        .or_else(|| {
            result
                .pointer("/verdict/error")
                .and_then(Value::as_str)
                .map(str::to_owned)
        })
        .unwrap_or_else(|| result["verdict"].to_string());
    let kind = result["torKind"]
        .as_str()
        .map(|kind| format!(" ({kind})"))
        .unwrap_or_default();
    let code = result["code"]
        .as_str()
        .map(|code| format!(" [{code}]"))
        .unwrap_or_default();
    format!("{step}: {error}{kind}{code}")
}

fn encode(text: &str) -> String {
    text.replace(':', "%3A")
}

fn one_cell(env: &Env, plan: &Plan, provider: &str, engine: Engine) -> (Verdict, String, Value) {
    let result = (|| -> Result<Value, String> {
        let browser = Browser::launch(engine)?;
        let answer = (|| {
            let page = browser.new_page(&env.config.preload(provider), false)?;
            page.navigate(&format!(
                "{}/anon-rpc-e2e?gw={}",
                plan.origin,
                encode(&env.config.gateway)
            ))?;
            let began = Instant::now();
            let mut errors = 0;
            // Bound: ends once `plan.deadline` passes, or after EVAL_ERRORS_MAX errors in a row.
            while began.elapsed() < plan.deadline {
                match page.eval(crate::js::E2E_RESULT) {
                    Ok(Value::String(text)) => {
                        return serde_json::from_str(&text)
                            .map_err(|e| format!("report isn't JSON: {e}"));
                    }
                    Ok(_) => errors = 0,
                    Err(error) => {
                        errors += 1;
                        if errors > EVAL_ERRORS_MAX {
                            return Err(error);
                        }
                    }
                }
                std::thread::sleep(REPORT_POLL);
            }
            if super::load::gateway_failed(&page.console()) {
                return Err("the gateway didn't connect".into());
            }
            Err(format!("no report in {} s", plan.deadline.as_secs()))
        })();
        browser.close();
        answer
    })();
    match result {
        Ok(report) => {
            let (verdict, reason) = verdict(provider, &report);
            (verdict, reason, report)
        }
        Err(error) => (Verdict::BenchBroken, error, json!(null)),
    }
}

pub fn run(env: &Env, plan: &Plan) -> Vec<Outcome> {
    let outcomes = Mutex::new(Vec::new());
    let mut tasks: Vec<Keyed<'_>> = Vec::new();
    for provider in &plan.providers {
        for &engine in &plan.engines {
            let outcomes = &outcomes;
            tasks.push(Keyed { key: provider.clone(), run: Box::new(move || {
                let began = Instant::now();
                let (verdict, reason, report) = one_cell(env, plan, provider, engine);
                env.record(
                    "e2e",
                    &json!({ "at": crate::env::unix_now(), "provider": provider, "engine": engine.name(), "verdict": verdict.name(), "reason": reason, "report": report, "wall_s": began.elapsed().as_secs_f64() }),
                );
                locked(outcomes).push(Outcome {
                    lane: "e2e".into(),
                    cell: format!("{provider} {}", engine.name()),
                    verdict,
                    reason,
                    wall_s: began.elapsed().as_secs_f64(),
                });
            }) });
        }
    }
    env.slots.run(&super::provider_cap, tasks);
    taken(outcomes)
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::verdict;

    #[test]
    fn judges_check_screen_reports() {
        let vectors: Value = serde_json::from_str(include_str!("../../vectors/e2e.json")).unwrap();
        let cases = vectors["verdict"].as_array().unwrap();
        assert!(!cases.is_empty(), "e2e.json has no verdict cases");
        for case in cases {
            let (got, reason) = verdict(case["requested"].as_str().unwrap(), &case["report"]);
            assert_eq!(
                got.name(),
                case["verdict"].as_str().unwrap(),
                "{}",
                case["name"]
            );
            for part in case["reason_contains"].as_array().unwrap() {
                let part = part.as_str().unwrap();
                assert!(reason.contains(part), "{}: {reason}", case["name"]);
            }
        }
    }
}
