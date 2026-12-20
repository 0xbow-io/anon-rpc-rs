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
    use super::*;

    const IOS_ARTI: &str = r#"{"platform":"ios","device":"4DB6CDAE-2534-4EB8-8F18-A2ABBB2DBA67","setup":{"platform":"ios","setup":true,"provider":"tor-js","saved":true},"onDevice":true,"torInForce":true,"provider":"tor-js","groupRpc":{"name":"group eth_chainId","ok":true,"ms":2307,"status":200,"result":"0x1"},"groupHeaders":{"name":"group echo headers","ok":true,"ms":987,"status":200,"userAgentPresent":true,"userAgent":"","headerNames":["host","user-agent","x-forwarded-proto","accept-encoding"]},"groupRelayer":{"name":"group relayer details","ok":true,"ms":579,"status":429,"message":"ThrottlerException: Too Many Requests"},"test":{"name":"Test (probeTorGateway)","ok":true,"ms":1122,"verdict":{"ok":true}},"draftRpc":{"name":"draft eth_chainId","ok":true,"ms":1611,"status":200,"result":"0x1"},"draftHeaders":{"name":"draft echo headers","ok":true,"ms":1385,"status":200,"userAgentPresent":true,"userAgent":"","headerNames":["host","user-agent","x-forwarded-proto","accept-encoding"]},"draftRelayer":{"name":"draft relayer details","ok":true,"ms":1223,"status":429,"message":"ThrottlerException: Too Many Requests"},"totalMs":9214}"#;

    #[test]
    fn a_real_report_passes_and_notes_rate_limits() {
        let report: Value = serde_json::from_str(IOS_ARTI).unwrap();
        let (verdict, reason) = verdict("tor-js", &report);
        assert_eq!(verdict, Verdict::Pass);
        assert!(reason.contains("6/6 calls"));
        assert!(reason.contains("2 answered 429"));
    }

    #[test]
    fn a_failed_test_fails_and_says_why() {
        let mut report: Value = serde_json::from_str(IOS_ARTI).unwrap();
        report["test"] = json!({"name":"Test (probeTorGateway)","ok":true,"ms":1700,"verdict":{"ok":false,"error":"exit refused"}});
        let (verdict, reason) = verdict("tor-js", &report);
        assert_eq!(verdict, Verdict::Fail);
        assert!(reason.contains("exit refused"), "{reason}");
    }

    #[test]
    fn a_report_for_another_provider_is_the_benchs_fault() {
        let report: Value = serde_json::from_str(IOS_ARTI).unwrap();
        assert_eq!(verdict("nox", &report).0, Verdict::BenchBroken);
    }

    #[test]
    fn a_report_missing_a_step_is_not_a_pass() {
        let mut report: Value = serde_json::from_str(IOS_ARTI).unwrap();
        report.as_object_mut().unwrap().remove("draftRpc");
        assert_eq!(verdict("tor-js", &report).0, Verdict::BenchBroken);
    }

    #[test]
    fn nym_may_lose_two_calls_and_nox_none() {
        let mut report: Value = serde_json::from_str(IOS_ARTI).unwrap();
        report["provider"] = json!("nym");
        report["groupRpc"]["ok"] = json!(false);
        report["groupHeaders"]["ok"] = json!(false);
        assert_eq!(verdict("nym", &report).0, Verdict::Pass);
        report["provider"] = json!("nox");
        assert_eq!(verdict("nox", &report).0, Verdict::Fail);
    }

    #[test]
    fn the_screens_own_error_fails() {
        let report = json!({ "error": "Tor not in force" });
        assert_eq!(verdict("nox", &report).0, Verdict::Fail);
    }
}
