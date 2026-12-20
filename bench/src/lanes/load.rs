use super::insert;
use crate::browser::{Browser, Direct, Engine, Ice, Page};
use crate::config::Frontend;
use serde_json::{Value, json};
use std::time::{Duration, Instant};

const EVAL_ERRORS_MAX: u32 = 20;
const POLL: Duration = Duration::from_millis(500);
const THROTTLE_OFF_RATE: f64 = 1.0;

pub struct Spec<'a> {
    pub engine: Engine,
    pub binary: Option<&'a str>,
    pub origin: &'a str,
    pub config: &'a Frontend,
    pub provider: &'a str,
    pub deadline: Duration,
    pub capture: bool,
    pub throttle: Option<f64>,
}

#[derive(Debug, Default, Clone)]
pub struct Load {
    pub start_s: f64,
    pub app_s: Option<f64>,
    pub fill_s: Option<f64>,
    pub full_s: Option<f64>,
    pub closed_s: Option<f64>,
    pub pct: u64,
    pub text: String,
    pub console: Vec<String>,
    pub direct: Vec<Direct>,
    pub host_wasm: Option<u64>,
    pub iframes: Option<u64>,
    pub resources: String,
}

pub fn run(spec: &Spec<'_>) -> Result<Load, String> {
    let began = Instant::now();
    let browser = Browser::launch_binary(spec.engine, spec.binary, Ice::Host)?;
    let result = (|| {
        let preload = spec.config.preload_counting_wasm(spec.provider);
        let page = browser.new_page(&preload, spec.capture)?;
        if let Some(rate) = spec.throttle {
            page.throttle_cpu(rate)?;
        }
        let mut load = Load {
            start_s: began.elapsed().as_secs_f64(),
            ..Load::default()
        };
        let sent = Instant::now();
        page.navigate(&format!("{}{}", spec.origin, spec.config.explore_path))?;
        let last = poll(&page, spec, sent, &mut load)?;
        load.pct = last.get("pct").and_then(Value::as_u64).unwrap_or(0);
        load.host_wasm = last.get("wasm").and_then(Value::as_u64);
        load.iframes = last.get("iframes").and_then(Value::as_u64);
        if load.full_s.is_none() {
            read_unfilled(&page, &mut load);
        }
        if spec.capture {
            load.direct = page.requests();
        }
        Ok(load)
    })();
    browser.close();
    result
}

fn check_expression(config: &Frontend) -> String {
    format!(
        "({{ app: (document.body?.innerText.length ?? 0) > 200, filled: !!({}), full: !!({}), closed: !!({}), pct: (document.body?.innerText.match(/%/g) ?? []).length, wasm: window.__hostWasm ?? null, iframes: document.querySelectorAll('iframe').length }})",
        config.filled, config.full, config.closed
    )
}

fn poll(page: &Page, spec: &Spec<'_>, sent: Instant, load: &mut Load) -> Result<Value, String> {
    let check = check_expression(spec.config);
    let mut errors = 0;
    let mut last = json!({});
    // Bound: ends once `spec.deadline` passes, all APYs show, or after EVAL_ERRORS_MAX errors in a row.
    while sent.elapsed() < spec.deadline {
        match page.eval(&check) {
            Ok(state) => {
                errors = 0;
                let closed_now = mark(load, &state, sent.elapsed().as_secs_f64());
                if closed_now && spec.throttle.is_some() {
                    page.throttle_cpu(THROTTLE_OFF_RATE)?;
                }
                last = state;
                if load.full_s.is_some() {
                    break;
                }
            }
            Err(error) => {
                errors += 1;
                if errors > EVAL_ERRORS_MAX {
                    return Err(error);
                }
            }
        }
        std::thread::sleep(POLL);
    }
    Ok(last)
}

fn mark(load: &mut Load, state: &Value, now: f64) -> bool {
    let shows = |key: &str| state.get(key).and_then(Value::as_bool) == Some(true);
    if load.app_s.is_none() && shows("app") {
        load.app_s = Some(now);
    }
    let closed_now = load.closed_s.is_none() && shows("closed");
    if closed_now {
        load.closed_s = Some(now);
    }
    if load.fill_s.is_none() && shows("filled") {
        load.fill_s = Some(now);
    }
    if load.full_s.is_none() && shows("full") {
        load.full_s = Some(now);
    }
    closed_now
}

fn read_unfilled(page: &Page, load: &mut Load) {
    load.text = page
        .eval("document.body?.innerText.slice(0, 3000)")
        .ok()
        .and_then(|v| v.as_str().map(str::to_owned))
        .unwrap_or_default();
    load.console = page.console();
    load.resources = page
        .eval(crate::js::RESOURCES)
        .ok()
        .and_then(|v| v.as_str().map(str::to_owned))
        .unwrap_or_default();
}

pub fn line(load: &Result<Load, String>, extra: Value, busy: Option<f64>) -> Value {
    let mut out = match load {
        Ok(l) => json!({
            "start_s": l.start_s, "app_s": l.app_s, "fill_s": l.fill_s, "full_s": l.full_s, "closed_s": l.closed_s,
            "filled": l.fill_s.is_some(), "full": l.full_s.is_some(), "pct": l.pct,
            "text": l.text, "console": l.console, "resources": l.resources, "host_wasm": l.host_wasm, "iframes": l.iframes,
            "busy": busy, "error": null,
        }),
        Err(error) => json!({ "filled": false, "full": false, "error": error, "busy": busy }),
    };
    if let (Some(out), Value::Object(extra)) = (out.as_object_mut(), extra) {
        out.extend(extra);
    }
    insert(&mut out, "at", json!(crate::env::unix_now()));
    out
}

pub fn gateway_failed(console: &[String]) -> bool {
    console
        .iter()
        .any(|line| line.contains("all gateways failed"))
}

pub fn anchors_failed(console: &[String]) -> bool {
    console
        .iter()
        .any(|line| line.contains("anchor.failed") || line.contains("kps.exchange.failed"))
}

pub fn rate_limited(text: &str, console: &[String]) -> bool {
    let hit = |t: &str| {
        let t = t.to_ascii_lowercase();
        t.contains("too many requests")
            || t.contains("throttler")
            || t.contains(" 429")
            || t.contains("rate limit")
    };
    hit(text) || console.iter().any(|line| hit(line))
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::rate_limited;

    #[test]
    fn sees_a_rate_limit() {
        let vectors: Value = serde_json::from_str(include_str!("../../vectors/load.json")).unwrap();
        let cases = vectors["rate_limited"].as_array().unwrap();
        assert!(!cases.is_empty(), "load.json has no rate_limited cases");
        for case in cases {
            let console: Vec<String> = case["console"]
                .as_array()
                .unwrap()
                .iter()
                .map(|line| line.as_str().unwrap().to_owned())
                .collect();
            let limited = rate_limited(case["text"].as_str().unwrap(), &console);
            assert_eq!(Some(limited), case["limited"].as_bool(), "{}", case["name"]);
        }
    }
}
