//! One cold load of a page, ended when it settles or its deadline passes.

use crate::browser::{Browser, Direct, Engine};
use crate::config::Frontend;
use serde_json::{Value, json};
use std::time::{Duration, Instant};

pub struct Spec<'a> {
    pub engine: Engine,
    pub binary: Option<&'a str>,
    pub origin: &'a str,
    pub config: &'a Frontend,
    pub provider: &'a str,
    pub deadline: Duration,
    pub capture: bool,
    /// Slows the page by this much until "worker closed" shows, then lets it run:
    /// a slow moment that causes the failure and then passes.
    pub throttle: Option<f64>,
}

#[derive(Debug, Default, Clone)]
pub struct Load {
    /// Seconds to a running browser and an empty page.
    pub start_s: f64,
    /// From navigation to the app's first screen, which needs no network beyond
    /// this machine, so it shows what load on the host costs.
    pub app_s: Option<f64>,
    /// From navigation to the first APY.
    pub fill_s: Option<f64>,
    /// From navigation to all of the first screen's APYs.
    pub full_s: Option<f64>,
    /// From navigation to "worker closed" showing.
    pub closed_s: Option<f64>,
    pub pct: u64,
    /// The page's text, when it didn't fill.
    pub text: String,
    pub console: Vec<String>,
    pub direct: Vec<Direct>,
    pub host_wasm: Option<u64>,
    pub iframes: Option<u64>,
    /// What a load that didn't fill had fetched, for reading why.
    pub resources: String,
}

pub fn run(spec: &Spec<'_>) -> Result<Load, String> {
    let began = Instant::now();
    let browser = Browser::launch_binary(spec.engine, spec.binary)?;
    let result = (|| {
        let preload = spec.config.preload_counting_wasm(spec.provider);
        let page = browser.new_page(&preload, spec.capture)?;
        if let Some(rate) = spec.throttle {
            page.throttle_cpu(rate)?;
        }
        let start_s = began.elapsed().as_secs_f64();
        let sent = Instant::now();
        page.navigate(&format!("{}{}", spec.origin, spec.config.explore_path))?;
        let check = format!(
            "({{ app: (document.body?.innerText.length ?? 0) > 200, filled: !!({}), full: !!({}), closed: !!({}), pct: (document.body?.innerText.match(/%/g) ?? []).length, wasm: window.__hostWasm ?? null, iframes: document.querySelectorAll('iframe').length }})",
            spec.config.filled, spec.config.full, spec.config.closed
        );
        let mut load = Load {
            start_s,
            ..Load::default()
        };
        let mut errors = 0;
        let mut last = json!({});
        while sent.elapsed() < spec.deadline {
            match page.eval(&check) {
                Ok(state) => {
                    errors = 0;
                    let now = sent.elapsed().as_secs_f64();
                    if load.app_s.is_none() && state["app"] == true {
                        load.app_s = Some(now);
                    }
                    if load.closed_s.is_none() && state["closed"] == true {
                        load.closed_s = Some(now);
                        if spec.throttle.is_some() {
                            page.throttle_cpu(1.0)?;
                        }
                    }
                    if load.fill_s.is_none() && state["filled"] == true {
                        load.fill_s = Some(now);
                    }
                    if load.full_s.is_none() && state["full"] == true {
                        load.full_s = Some(now);
                    }
                    last = state;
                    if load.full_s.is_some() {
                        break;
                    }
                }
                // A document mid-navigation can't evaluate.
                Err(error) => {
                    errors += 1;
                    if errors > 20 {
                        return Err(error);
                    }
                }
            }
            std::thread::sleep(Duration::from_millis(500));
        }
        load.pct = last["pct"].as_u64().unwrap_or(0);
        load.host_wasm = last["wasm"].as_u64();
        load.iframes = last["iframes"].as_u64();
        if load.full_s.is_none() {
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
        if spec.capture {
            load.direct = page.requests();
        }
        Ok(load)
    })();
    browser.close();
    result
}

/// A load as one results line.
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
    out["at"] = json!(crate::env::unix_now());
    out
}

/// Whether the worker logged that no gateway connected. The worker carries on after
/// this, so it explains only a load that then didn't fill.
pub fn gateway_failed(console: &[String]) -> bool {
    console
        .iter()
        .any(|line| line.contains("all gateways failed"))
}

/// Whether Nox's KPS anchors refused or failed this load's worker. Whether the limit
/// behind this is per address or shared by every user isn't known, so a run reports
/// these by name and still counts them against the claim.
pub fn anchors_failed(console: &[String]) -> bool {
    console
        .iter()
        .any(|line| line.contains("anchor.failed") || line.contains("kps.exchange.failed"))
}

/// Things a run reads from page text when a load failed: an endpoint's rate limit
/// is not the app's failure.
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
    use super::*;

    #[test]
    fn sees_a_rate_limit() {
        assert!(rate_limited("ThrottlerException: Too Many Requests", &[]));
        assert!(rate_limited("", &["error: HTTP 429 from host".into()]));
        assert!(!rate_limited("worker closed", &["warn: slow".into()]));
    }
}
