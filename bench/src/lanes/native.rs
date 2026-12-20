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
const IOS_REPORT_PORT: u16 = 9100;
const REPORT_POLL: Duration = Duration::from_millis(250);
const SETUP_LIMIT: Duration = Duration::from_secs(120);
const CHECK_LIMIT: Duration = Duration::from_secs(300);
const EXPLORE_POLL: Duration = Duration::from_secs(2);
const LANDING_TAPS_MAX: u32 = 3;
const LANDING_LINKS: [&str; 5] = [
    "Explore",
    "Explore pools",
    "Open app",
    "Get started",
    "Enter app",
];
const SCREEN_CHARS_MAX: usize = 300;
const SHARED_EMULATOR: &str = "emulator-5554";
const DROP_WARM_S: u64 = 30;
const DROP_AFTER_S: u64 = 120;
const DROP_PROBE_DELAY_S: u64 = 3;
const NETWORK_BACK_S_MAX: f64 = 60.0;
const DROP_REPORT_GRACE_S: u64 = 180;

#[derive(Debug, PartialEq)]
pub enum LogReport {
    Whole(Value),
    CutDrop(Vec<Value>),
}

pub fn parse_log_line(line: &str) -> Option<LogReport> {
    const QUOTED: &str = "'[anon-rpc-e2e]', '";
    let text = line
        .get(line.find(QUOTED)? + QUOTED.len()..)?
        .trim_end_matches('\'');
    if let Ok(value) = serde_json::from_str::<Value>(text) {
        return Some(LogReport::Whole(value));
    }
    if text.contains("\"drop\":true") {
        return Some(LogReport::CutDrop(whole_calls(text)));
    }
    None
}

fn whole_calls(text: &str) -> Vec<Value> {
    let mut calls = Vec::new();
    let mut rest = text;
    // Bound: each pass moves `rest` past one `}`, so the loop ends at the end of `text`.
    while let Some(at) = rest.find("{\"sent\":") {
        let Some((_, from_call)) = rest.split_at_checked(at) else {
            break;
        };
        let Some(end) = from_call.find('}') else {
            break;
        };
        let Some((call, after)) = from_call.split_at_checked(end + 1) else {
            break;
        };
        match serde_json::from_str::<Value>(call) {
            Ok(call) => calls.push(call),
            Err(_) => break,
        }
        rest = after;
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

fn wait_report(
    reports: &Receiver<Value>,
    want: impl Fn(&Value) -> bool,
    limit: Duration,
) -> Result<Value, String> {
    let began = Instant::now();
    // Bound: ends once `limit` passes.
    while began.elapsed() < limit {
        if let Ok(report) = reports.recv_timeout(REPORT_POLL)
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
    detail: &Value,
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

fn broken(env: &Env, cell: &str, began: Instant, reason: String) -> Outcome {
    outcome(env, cell, began, Verdict::BenchBroken, reason, &Value::Null)
}

fn on_device_reports(raw: Receiver<String>) -> Receiver<Value> {
    let (tx, reports) = channel();
    std::thread::spawn(move || {
        // Bound: ends when the report server drops its sender, at the latest when the process exits.
        while let Ok(text) = raw.recv() {
            if let Ok(value) = serde_json::from_str::<Value>(&text)
                && value.get("onDevice").and_then(Value::as_bool) != Some(false)
            {
                let _ = tx.send(value);
            }
        }
    });
    reports
}

fn ios_setup(env: &Env, sim: &str, reports: &Receiver<Value>) -> Result<Value, String> {
    let _ = simctl(&["terminate", sim, APP]);
    simctl(&[
        "openurl",
        sim,
        &format!(
            "privacypools://anon-rpc-e2e?setup=tor-js&gw={}",
            encode(&env.config.gateway)
        ),
    ])?;
    wait_report(reports, |r| r["setup"] == true, SETUP_LIMIT)
}

fn ios_check(env: &Env, sim: &str, reports: &Receiver<Value>, run: usize) -> Outcome {
    let started = Instant::now();
    let cell = format!("ios checks {run}");
    let report = (|| {
        let _ = simctl(&["terminate", sim, APP]);
        simctl(&["openurl", sim, "privacypools://anon-rpc-e2e"])?;
        wait_report(
            reports,
            |r| r["setup"] != true && r.get("onDevice").is_some(),
            CHECK_LIMIT,
        )
    })();
    match report {
        Ok(report) => {
            let (verdict, reason) = e2e::verdict("tor-js", &report);
            outcome(env, &cell, started, verdict, reason, &report)
        }
        Err(error) => broken(env, &cell, started, error),
    }
}

pub fn ios_checks(env: &Env, runs: usize) -> Vec<Outcome> {
    let began = Instant::now();
    let sim = ios_simulator();
    let raw = match crate::serve::serve_reports(IOS_REPORT_PORT) {
        Ok(raw) => raw,
        Err(error) => return vec![broken(env, "ios checks", began, error)],
    };
    let reports = on_device_reports(raw);
    if let Err(error) = ios_setup(env, &sim, &reports) {
        return vec![broken(env, "ios checks", began, format!("setup: {error}"))];
    }
    let out = (0..runs)
        .map(|run| ios_check(env, &sim, &reports, run))
        .collect();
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
    // Bound: ends once `limit` passes.
    while began.elapsed() < limit {
        if let Ok(report) = log.reports.recv_timeout(REPORT_POLL)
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

fn stop_android_app(serial: &str) {
    let _ = adb(serial, &["shell", "am", "force-stop", APP]);
}

fn save_android_settings(env: &Env, serial: &str, log: &Logcat) -> Result<(), String> {
    stop_android_app(serial);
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
        SETUP_LIMIT,
    )?;
    stop_android_app(serial);
    Ok(())
}

fn android_check(env: &Env, serial: &str, log: &Logcat, run: usize) -> Outcome {
    let started = Instant::now();
    let cell = format!("android checks {run}");
    let report = (|| {
        stop_android_app(serial);
        open_android(serial, "privacypools://anon-rpc-e2e")?;
        wait_log(
            log,
            |r| matches!(r, LogReport::Whole(v) if v.get("onDevice").is_some()),
            CHECK_LIMIT,
        )
    })();
    match report {
        Ok(LogReport::Whole(report)) => {
            let (verdict, reason) = e2e::verdict("tor-js", &report);
            outcome(env, &cell, started, verdict, reason, &report)
        }
        Ok(LogReport::CutDrop(_)) => {
            broken(env, &cell, started, "a drop report came instead".into())
        }
        Err(error) => broken(env, &cell, started, error),
    }
}

pub fn android_checks(env: &Env, runs: usize) -> Vec<Outcome> {
    let began = Instant::now();
    let serial = android_serial();
    let log = match logcat(&serial) {
        Ok(log) => log,
        Err(error) => return vec![broken(env, "android checks", began, error)],
    };
    if let Err(error) = save_android_settings(env, &serial, &log) {
        return vec![broken(
            env,
            "android checks",
            began,
            format!("setup: {error}"),
        )];
    }
    let out = (0..runs)
        .map(|run| android_check(env, &serial, &log, run))
        .collect();
    stop_android_app(&serial);
    out
}

fn nodes(dump: &str) -> Vec<(String, i32, i32)> {
    let mut out = Vec::new();
    for node in dump.split("<node ").skip(1) {
        let attr = |name: &str| {
            let key = format!("{name}=\"");
            let value = node.get(node.find(&key)? + key.len()..)?;
            let end = value.find('"')?;
            value.get(..end).map(str::to_owned)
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
            out.push((text, i32::midpoint(x1, x2), i32::midpoint(y1, y2)));
        }
    }
    out
}

pub fn shows_apy(texts: &[String]) -> bool {
    texts.iter().any(|t| {
        let digit_before = |at: usize| {
            t.get(..at)
                .is_some_and(|head| head.ends_with(|c: char| c.is_ascii_digit()))
        };
        t.find("% APY").is_some_and(digit_before) || (t.ends_with('%') && digit_before(t.len() - 1))
    })
}

fn read_explore(
    serial: &str,
    began: Instant,
    limit: Duration,
) -> Result<(bool, Vec<String>), String> {
    open_android(serial, "privacypools://explore")?;
    let mut last = Vec::new();
    let mut tapped = 0;
    // Bound: ends once `limit` passes.
    while began.elapsed() < limit {
        std::thread::sleep(EXPLORE_POLL);
        let dump = adb(serial, &["exec-out", "uiautomator", "dump", "/dev/tty"])?;
        let found = nodes(&dump);
        last = found
            .iter()
            .map(|n| n.0.clone())
            .filter(|t| !t.is_empty())
            .collect();
        if shows_apy(&last) {
            return Ok((true, last));
        }
        if tapped < LANDING_TAPS_MAX
            && let Some((_, x, y)) = found.iter().find(|n| LANDING_LINKS.contains(&n.0.as_str()))
        {
            adb(
                serial,
                &["shell", "input", "tap", &x.to_string(), &y.to_string()],
            )?;
            tapped += 1;
        }
    }
    Ok((false, last))
}

pub fn android_explore(env: &Env, limit: Duration) -> Outcome {
    let serial = android_serial();
    let setup = logcat(&serial).and_then(|log| save_android_settings(env, &serial, &log));
    let began = Instant::now();
    let result = setup.and_then(|()| read_explore(&serial, began, limit));
    stop_android_app(&serial);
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
            &Value::Null,
        ),
        Ok((false, last)) => outcome(
            env,
            "android explore",
            began,
            Verdict::Fail,
            format!(
                "no APY in {} s; screen: {}",
                limit.as_secs(),
                last.join(" | ")
                    .chars()
                    .take(SCREEN_CHARS_MAX)
                    .collect::<String>()
            ),
            &json!(last),
        ),
        Err(error) => broken(env, "android explore", began, error),
    }
}

fn airplane(serial: &str, on: bool) -> Result<String, String> {
    adb(
        serial,
        &[
            "shell",
            "cmd",
            "connectivity",
            "airplane-mode",
            if on { "enable" } else { "disable" },
        ],
    )
}

fn reachable(serial: &str) -> bool {
    adb(serial, &["shell", "ping", "-c", "1", "-W", "2", "1.1.1.1"]).is_ok()
}

struct DropRun {
    calls: Vec<Value>,
    down_s: f64,
    up_s: f64,
    cut: bool,
    network_back_s: f64,
}

impl DropRun {
    fn detail(&self) -> Value {
        json!({ "calls": self.calls, "down_s": self.down_s, "up_s": self.up_s, "cut": self.cut, "network_back_s": self.network_back_s })
    }
}

fn network_back_s(serial: &str, t0: Instant, up_s: f64) -> Option<f64> {
    // Bound: ends once the device answers a ping, or NETWORK_BACK_S_MAX after the network returns.
    while t0.elapsed().as_secs_f64() < up_s + NETWORK_BACK_S_MAX {
        if reachable(serial) {
            return Some(t0.elapsed().as_secs_f64() - up_s);
        }
    }
    None
}

fn drop_run(env: &Env, serial: &str, down: u64) -> Result<DropRun, String> {
    airplane(serial, false)?;
    let log = logcat(serial)?;
    save_android_settings(env, serial, &log)?;
    let total = DROP_WARM_S + down + DROP_AFTER_S;
    open_android(serial, &format!("privacypools://anon-rpc-e2e?drop={total}"))?;
    let t0 = Instant::now();
    std::thread::sleep(Duration::from_secs(DROP_WARM_S));
    airplane(serial, true)?;
    let down_s = t0.elapsed().as_secs_f64();
    std::thread::sleep(Duration::from_secs(DROP_PROBE_DELAY_S));
    let during = reachable(serial);
    std::thread::sleep(Duration::from_secs(down.saturating_sub(DROP_PROBE_DELAY_S)));
    airplane(serial, false)?;
    let up_s = t0.elapsed().as_secs_f64();
    let back_s = network_back_s(serial, t0, up_s);
    if during {
        return Err(
            "the device stayed reachable in airplane mode, so the fault never happened".into(),
        );
    }
    let Some(network_back_s) = back_s else {
        return Err(format!(
            "the network didn't come back within {NETWORK_BACK_S_MAX} s"
        ));
    };
    let report = wait_log(
        &log,
        |r| match r {
            LogReport::Whole(v) => v["drop"] == true || v.get("error").is_some(),
            LogReport::CutDrop(_) => true,
        },
        Duration::from_secs(total + DROP_REPORT_GRACE_S),
    )?;
    let (calls, cut) = match report {
        LogReport::Whole(v) => (
            v.get("calls")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default(),
            false,
        ),
        LogReport::CutDrop(calls) => (calls, true),
    };
    Ok(DropRun {
        calls,
        down_s,
        up_s,
        cut,
        network_back_s,
    })
}

pub fn android_drop(env: &Env, down: u64, allow_shared: bool) -> Outcome {
    let began = Instant::now();
    let serial = android_serial();
    let cell = format!("android drop {down} s");
    if serial == SHARED_EMULATOR && !allow_shared {
        return broken(
            env,
            &cell,
            began,
            format!("{SHARED_EMULATOR} is shared; set ANDROID_SERIAL to one this run owns"),
        );
    }
    let result = drop_run(env, &serial, down);
    let _ = airplane(&serial, false);
    stop_android_app(&serial);
    match result {
        Ok(run) => {
            let read = app_drop::phases(&run.calls, run.down_s, run.up_s);
            let (verdict, reason) = app_drop::verdict(std::slice::from_ref(&read), 0);
            let reason = format!(
                "{} calls, before {:?}, network back in {:.1} s; {reason}",
                run.calls.len(),
                read.before,
                run.network_back_s
            );
            let verdict = if run.cut {
                Verdict::BenchBroken
            } else {
                verdict
            };
            outcome(env, &cell, began, verdict, reason, &run.detail())
        }
        Err(error) => broken(env, &cell, began, error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
