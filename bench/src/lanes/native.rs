//! Native Arti through the app's Release build on the simulator and the emulator:
//! calls and the settings Test, Explore, and a network drop. These reuse a build
//! that carries the check screen, so they take seconds where a build takes minutes.
//!
//! iOS posts its reports to port 9100. An Android Release build blocks cleartext,
//! so its reports come from logcat, where Hermes quotes each argument and a line is
//! cut near 4 KB.

use super::app_drop;
use super::e2e;
use crate::browser::{adb, android_serial, ios_simulator};
use crate::env::Env;
use crate::verdict::{Outcome, Verdict};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader};
use std::process::{Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::time::{Duration, Instant};

const APP: &str = "com.privacypools.v2";

/// A report line as logcat gives it.
#[derive(Debug, PartialEq)]
pub enum LogReport {
    Whole(Value),
    /// A drop report cut at logcat's line limit: the calls that arrived whole.
    CutDrop(Vec<Value>),
}

/// Reads one logcat line, which Hermes writes as `'[anon-rpc-e2e]', '{...}'`.
pub fn parse_log_line(line: &str) -> Option<LogReport> {
    const QUOTED: &str = "'[anon-rpc-e2e]', '";
    let text = line[line.find(QUOTED)? + QUOTED.len()..].trim_end_matches('\'');
    if let Ok(value) = serde_json::from_str::<Value>(text) {
        return Some(LogReport::Whole(value));
    }
    if text.contains("\"drop\":true") {
        return Some(LogReport::CutDrop(whole_calls(text)));
    }
    None
}

/// The `{"sent":...}` objects in a report that was cut, up to the last whole one.
fn whole_calls(text: &str) -> Vec<Value> {
    let mut calls = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find("{\"sent\":") {
        rest = &rest[at..];
        let Some(end) = rest.find('}') else { break };
        match serde_json::from_str::<Value>(&rest[..=end]) {
            Ok(call) => calls.push(call),
            Err(_) => break,
        }
        rest = &rest[end + 1..];
    }
    calls
}

fn simctl(args: &[&str]) -> Result<String, String> {
    let output = Command::new("xcrun")
        .arg("simctl")
        .args(args)
        .output()
        .map_err(|e| format!("simctl: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "simctl {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Waits for a report that `want` accepts.
fn wait_report(
    reports: &Receiver<Value>,
    want: impl Fn(&Value) -> bool,
    limit: Duration,
) -> Result<Value, String> {
    let began = Instant::now();
    while began.elapsed() < limit {
        if let Ok(report) = reports.recv_timeout(Duration::from_millis(250))
            && want(&report)
        {
            return Ok(report);
        }
    }
    Err(format!("no report in {} s", limit.as_secs()))
}

fn encode(text: &str) -> String {
    text.replace(':', "%3A")
}

fn outcome(
    env: &Env,
    cell: &str,
    began: Instant,
    verdict: Verdict,
    reason: String,
    detail: Value,
) -> Outcome {
    env.record("native", &json!({ "at": crate::env::unix_now(), "cell": cell, "verdict": verdict.name(), "reason": reason, "detail": detail }));
    Outcome {
        lane: "native".into(),
        cell: cell.to_owned(),
        verdict,
        reason,
        wall_s: began.elapsed().as_secs_f64(),
    }
}

/// The check screen on the iOS simulator.
pub fn ios_checks(env: &Env, runs: usize) -> Vec<Outcome> {
    let began = Instant::now();
    let sim = ios_simulator();
    let raw = match crate::serve::serve_reports(9100) {
        Ok(raw) => raw,
        Err(error) => {
            return vec![outcome(
                env,
                "ios checks",
                began,
                Verdict::BenchBroken,
                error,
                Value::Null,
            )];
        }
    };
    let (tx, reports) = channel();
    std::thread::spawn(move || {
        while let Ok(text) = raw.recv() {
            if let Ok(value) = serde_json::from_str::<Value>(&text)
                && value["onDevice"] != false
            {
                let _ = tx.send(value);
            }
        }
    });
    let mut out = Vec::new();
    let setup = (|| {
        let _ = simctl(&["terminate", &sim, APP]);
        simctl(&[
            "openurl",
            &sim,
            &format!(
                "privacypools://anon-rpc-e2e?setup=tor-js&gw={}",
                encode(&env.config.gateway)
            ),
        ])?;
        wait_report(&reports, |r| r["setup"] == true, Duration::from_secs(120))
    })();
    if let Err(error) = setup {
        return vec![outcome(
            env,
            "ios checks",
            began,
            Verdict::BenchBroken,
            format!("setup: {error}"),
            Value::Null,
        )];
    }
    for run in 0..runs {
        let started = Instant::now();
        let cell = format!("ios checks {run}");
        let report = (|| {
            let _ = simctl(&["terminate", &sim, APP]);
            simctl(&["openurl", &sim, "privacypools://anon-rpc-e2e"])?;
            wait_report(
                &reports,
                |r| r["setup"] != true && r.get("onDevice").is_some(),
                Duration::from_secs(300),
            )
        })();
        out.push(match report {
            Ok(report) => {
                let (verdict, reason) = e2e::verdict("tor-js", &report);
                outcome(env, &cell, started, verdict, reason, report)
            }
            Err(error) => outcome(
                env,
                &cell,
                started,
                Verdict::BenchBroken,
                error,
                Value::Null,
            ),
        });
    }
    let _ = simctl(&["terminate", &sim, APP]);
    out
}

struct Logcat {
    child: std::process::Child,
    reports: Receiver<LogReport>,
}

fn logcat(serial: &str) -> Result<Logcat, String> {
    adb(serial, &["logcat", "-c"])?;
    let mut child = Command::new("adb")
        .args(["-s", serial, "logcat", "-v", "raw", "-s", "ReactNativeJS:*"])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("adb logcat: {e}"))?;
    let stdout = child.stdout.take().ok_or("adb logcat gave no stdout")?;
    let (tx, reports) = channel();
    std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if let Some(report) = parse_log_line(&line) {
                let _ = tx.send(report);
            }
        }
    });
    Ok(Logcat { child, reports })
}

impl Drop for Logcat {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn wait_log(
    log: &Logcat,
    want: impl Fn(&LogReport) -> bool,
    limit: Duration,
) -> Result<LogReport, String> {
    let began = Instant::now();
    while began.elapsed() < limit {
        if let Ok(report) = log.reports.recv_timeout(Duration::from_millis(250))
            && want(&report)
        {
            return Ok(report);
        }
    }
    Err(format!("no report in logcat in {} s", limit.as_secs()))
}

fn open_android(serial: &str, url: &str) -> Result<(), String> {
    adb(
        serial,
        &[
            "shell",
            "am",
            "start",
            "-a",
            "android.intent.action.VIEW",
            "-d",
            &format!("'{url}'"),
            APP,
        ],
    )
    .map(|_| ())
}

fn save_android_settings(env: &Env, serial: &str, log: &Logcat) -> Result<(), String> {
    let _ = adb(serial, &["shell", "am", "force-stop", APP]);
    open_android(
        serial,
        &format!(
            "privacypools://anon-rpc-e2e?setup=tor-js&gw={}",
            encode(&env.config.gateway)
        ),
    )?;
    wait_log(
        log,
        |r| matches!(r, LogReport::Whole(v) if v["setup"] == true),
        Duration::from_secs(120),
    )?;
    let _ = adb(serial, &["shell", "am", "force-stop", APP]);
    Ok(())
}

/// The check screen on the Android emulator.
pub fn android_checks(env: &Env, runs: usize) -> Vec<Outcome> {
    let began = Instant::now();
    let serial = android_serial();
    let log = match logcat(&serial) {
        Ok(log) => log,
        Err(error) => {
            return vec![outcome(
                env,
                "android checks",
                began,
                Verdict::BenchBroken,
                error,
                Value::Null,
            )];
        }
    };
    if let Err(error) = save_android_settings(env, &serial, &log) {
        return vec![outcome(
            env,
            "android checks",
            began,
            Verdict::BenchBroken,
            format!("setup: {error}"),
            Value::Null,
        )];
    }
    let mut out = Vec::new();
    for run in 0..runs {
        let started = Instant::now();
        let cell = format!("android checks {run}");
        let report = (|| {
            let _ = adb(&serial, &["shell", "am", "force-stop", APP]);
            open_android(&serial, "privacypools://anon-rpc-e2e")?;
            wait_log(
                &log,
                |r| matches!(r, LogReport::Whole(v) if v.get("onDevice").is_some()),
                Duration::from_secs(300),
            )
        })();
        out.push(match report {
            Ok(LogReport::Whole(report)) => {
                let (verdict, reason) = e2e::verdict("tor-js", &report);
                outcome(env, &cell, started, verdict, reason, report)
            }
            Ok(LogReport::CutDrop(_)) => outcome(
                env,
                &cell,
                started,
                Verdict::BenchBroken,
                "a drop report came instead".into(),
                Value::Null,
            ),
            Err(error) => outcome(
                env,
                &cell,
                started,
                Verdict::BenchBroken,
                error,
                Value::Null,
            ),
        });
    }
    let _ = adb(&serial, &["shell", "am", "force-stop", APP]);
    out
}

/// One node of a `uiautomator dump`: its text and the middle of its bounds.
fn nodes(dump: &str) -> Vec<(String, i32, i32)> {
    let mut out = Vec::new();
    for node in dump.split("<node ").skip(1) {
        let attr = |name: &str| {
            let key = format!("{name}=\"");
            let at = node.find(&key)? + key.len();
            let end = node[at..].find('"')? + at;
            Some(node[at..end].to_owned())
        };
        let (Some(text), Some(bounds)) = (attr("text"), attr("bounds")) else {
            continue;
        };
        let text = if text.is_empty() {
            attr("content-desc").unwrap_or_default()
        } else {
            text
        };
        let numbers: Vec<i32> = bounds
            .split(|c: char| !c.is_ascii_digit())
            .filter(|p| !p.is_empty())
            .filter_map(|p| p.parse().ok())
            .collect();
        if let [x1, y1, x2, y2] = numbers[..] {
            out.push((text, (x1 + x2) / 2, (y1 + y2) / 2));
        }
    }
    out
}

/// Whether a screen's text shows an APY, which is more than a screenshot proves.
pub fn shows_apy(texts: &[String]) -> bool {
    texts.iter().any(|t| {
        let digit_before = |at: usize| t[..at].ends_with(|c: char| c.is_ascii_digit());
        t.find("% APY").is_some_and(digit_before) || (t.ends_with('%') && digit_before(t.len() - 1))
    })
}

/// Explore in the Android app: tap through the landing screen, then read the
/// screen until APYs show.
pub fn android_explore(env: &Env, limit: Duration) -> Outcome {
    let serial = android_serial();
    let setup = logcat(&serial).and_then(|log| save_android_settings(env, &serial, &log));
    let began = Instant::now();
    let result = setup.and_then(|()| -> Result<(bool, Vec<String>), String> {
        open_android(&serial, "privacypools://explore")?;
        let mut last = Vec::new();
        let mut tapped = 0;
        while began.elapsed() < limit {
            std::thread::sleep(Duration::from_secs(2));
            let dump = adb(&serial, &["exec-out", "uiautomator", "dump", "/dev/tty"])?;
            let found = nodes(&dump);
            last = found
                .iter()
                .map(|n| n.0.clone())
                .filter(|t| !t.is_empty())
                .collect();
            if shows_apy(&last) {
                return Ok((true, last));
            }
            // The landing screen leads with this link until it's been dismissed.
            if tapped < 3
                && let Some((_, x, y)) = found.iter().find(|n| {
                    matches!(
                        n.0.as_str(),
                        "Explore" | "Explore pools" | "Open app" | "Get started" | "Enter app"
                    )
                })
            {
                adb(
                    &serial,
                    &["shell", "input", "tap", &x.to_string(), &y.to_string()],
                )?;
                tapped += 1;
            }
        }
        Ok((false, last))
    });
    let _ = adb(&serial, &["shell", "am", "force-stop", APP]);
    match result {
        Ok((true, _)) => outcome(
            env,
            "android explore",
            began,
            Verdict::Pass,
            format!(
                "APYs read from the screen in {:.0} s",
                began.elapsed().as_secs_f64()
            ),
            Value::Null,
        ),
        Ok((false, last)) => outcome(
            env,
            "android explore",
            began,
            Verdict::Fail,
            format!(
                "no APY in {} s; screen: {}",
                limit.as_secs(),
                last.join(" | ").chars().take(300).collect::<String>()
            ),
            json!(last),
        ),
        Err(error) => outcome(
            env,
            "android explore",
            began,
            Verdict::BenchBroken,
            error,
            Value::Null,
        ),
    }
}

/// Arti recovers from a network drop on the Android emulator: airplane mode cuts
/// the device, which a shared emulator's other users would feel, so this refuses
/// the shared one unless told.
pub fn android_drop(env: &Env, down: u64, allow_shared: bool) -> Outcome {
    const WARM: u64 = 30;
    // Arti took 53 s after a 30 s drop, so a shorter window can't tell slow from stuck.
    const AFTER: u64 = 120;
    let began = Instant::now();
    let serial = android_serial();
    let cell = format!("android drop {down} s");
    if serial == "emulator-5554" && !allow_shared {
        return outcome(
            env,
            &cell,
            began,
            Verdict::BenchBroken,
            "emulator-5554 is shared; set ANDROID_SERIAL to one this run owns".into(),
            Value::Null,
        );
    }
    let airplane = |on: bool| {
        adb(
            &serial,
            &[
                "shell",
                "cmd",
                "connectivity",
                "airplane-mode",
                if on { "enable" } else { "disable" },
            ],
        )
    };
    let reachable = || adb(&serial, &["shell", "ping", "-c", "1", "-W", "2", "1.1.1.1"]).is_ok();
    let result = (|| -> Result<Value, String> {
        airplane(false)?;
        let log = logcat(&serial)?;
        save_android_settings(env, &serial, &log)?;
        let total = WARM + down + AFTER;
        open_android(
            &serial,
            &format!("privacypools://anon-rpc-e2e?drop={total}"),
        )?;
        let t0 = Instant::now();
        std::thread::sleep(Duration::from_secs(WARM));
        airplane(true)?;
        let down_s = t0.elapsed().as_secs_f64();
        std::thread::sleep(Duration::from_secs(3));
        let during = reachable();
        std::thread::sleep(Duration::from_secs(down.saturating_sub(3)));
        airplane(false)?;
        let up_s = t0.elapsed().as_secs_f64();
        let mut network_back_s = None;
        while t0.elapsed().as_secs_f64() < up_s + 60.0 {
            if reachable() {
                network_back_s = Some(t0.elapsed().as_secs_f64() - up_s);
                break;
            }
        }
        if during {
            return Err(
                "the device stayed reachable in airplane mode, so the fault never happened".into(),
            );
        }
        if network_back_s.is_none() {
            return Err("the network didn't come back within 60 s".into());
        }
        let report = wait_log(
            &log,
            |r| match r {
                LogReport::Whole(v) => v["drop"] == true || v.get("error").is_some(),
                LogReport::CutDrop(_) => true,
            },
            Duration::from_secs(total + 180),
        )?;
        let (calls, cut) = match report {
            LogReport::Whole(v) => (v["calls"].as_array().cloned().unwrap_or_default(), false),
            LogReport::CutDrop(calls) => (calls, true),
        };
        Ok(
            json!({ "calls": calls, "down_s": down_s, "up_s": up_s, "cut": cut, "network_back_s": network_back_s }),
        )
    })();
    let _ = airplane(false);
    let _ = adb(&serial, &["shell", "am", "force-stop", APP]);
    match result {
        Ok(detail) => {
            let calls = detail["calls"].as_array().cloned().unwrap_or_default();
            let read = app_drop::phases(
                &calls,
                detail["down_s"].as_f64().unwrap_or(0.0),
                detail["up_s"].as_f64().unwrap_or(0.0),
            );
            let (verdict, reason) = app_drop::verdict(std::slice::from_ref(&read), 0);
            let reason = format!(
                "{} calls, before {:?}, network back in {:.1} s; {reason}",
                calls.len(),
                read.before,
                detail["network_back_s"].as_f64().unwrap_or(f64::NAN)
            );
            // Logcat cut the report, so later failures may be missing.
            let verdict = if detail["cut"] == true {
                Verdict::BenchBroken
            } else {
                verdict
            };
            outcome(env, &cell, began, verdict, reason, detail)
        }
        Err(error) => outcome(env, &cell, began, Verdict::BenchBroken, error, Value::Null),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Real lines from `android-logcat-raw.log` and the drop lane, 2026-11-05.
    const SETUP: &str = r#"'[anon-rpc-e2e]', '{"platform":"android","setup":true,"provider":"tor-js","saved":true}'"#;
    const MOUNT: &str = r#"'[anon-rpc-e2e] mount', '{"setup":"tor-js","gw":"152.236.3.22:12298:uEiCH0VdbhryzJcMtCfB0vLA4sOvHdQ4hq5w7CopcwU59bQ"}'"#;

    #[test]
    fn reads_hermes_quoted_reports() {
        let LogReport::Whole(value) = parse_log_line(SETUP).unwrap() else {
            panic!("not whole")
        };
        assert_eq!(value["provider"], "tor-js");
        assert_eq!(value["setup"], true);
    }

    #[test]
    fn a_mount_line_is_not_a_report() {
        assert_eq!(parse_log_line(MOUNT), None);
        assert_eq!(parse_log_line("something else"), None);
    }

    #[test]
    fn salvages_a_report_logcat_cut() {
        let line = r#"'[anon-rpc-e2e]', '{"platform":"android","drop":true,"seconds":240,"calls":[{"sent":0,"ms":6082,"ok":true},{"sent":5017,"ms":1299,"ok":true},{"sent":60083,"ms":60000,"ok":false,"error":"aborted"},{"sent":650"#;
        let LogReport::CutDrop(calls) = parse_log_line(line).unwrap() else {
            panic!("not cut")
        };
        assert_eq!(calls.len(), 3);
        assert_eq!(calls[2]["error"], "aborted");
    }

    #[test]
    fn a_cut_line_that_is_not_a_drop_is_nothing() {
        assert_eq!(
            parse_log_line(r#"'[anon-rpc-e2e]', '{"platform":"android","groupRpc":{"#),
            None
        );
    }

    #[test]
    fn reads_a_ui_dump() {
        let dump = r#"<?xml version='1.0'?><hierarchy><node index="0" text="" content-desc="Explore" bounds="[0,100][200,300]" /><node text="1.18% APY" content-desc="" bounds="[10,10][20,20]" /></hierarchy>"#;
        let found = nodes(dump);
        assert_eq!(found[0], ("Explore".to_owned(), 100, 200));
        assert_eq!(found[1].0, "1.18% APY");
    }

    #[test]
    fn an_apy_needs_a_number() {
        assert!(shows_apy(&["1.18% APY".to_owned()]));
        assert!(shows_apy(&["3.05%".to_owned()]));
        assert!(!shows_apy(&[
            "APY".to_owned(),
            "Explore".to_owned(),
            "%".to_owned(),
            "--% APY".to_owned()
        ]));
    }
}
