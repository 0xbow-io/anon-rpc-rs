use super::{insert, locked, share, taken};
use crate::browser::{Browser, Engine, Page};
use crate::env::{Env, Keyed};
use crate::js;
use crate::relay::{DropMode, Relay};
use crate::serve::{Site, serve};
use crate::verdict::{Outcome, Verdict};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;
use std::time::{Duration, Instant};

const WINDOW_CAP_NOX: usize = 4;
const WINDOW_CAP_OTHER: usize = 8;
const IDLE_CLOSE_NYM_MS: u64 = 90_000;
const IDLE_CLOSE_OTHER_MS: u64 = 120_000;
const CALL_MS: u64 = 85_000;
const READY_MS: u64 = 180_000;
const HARNESS_LOAD_LIMIT: Duration = Duration::from_secs(30);
const HARNESS_POLL: Duration = Duration::from_millis(100);
const DRIVE_POLL: Duration = Duration::from_millis(250);
const RESULT_GRACE_S: u64 = 300;

#[derive(Clone, Debug)]
pub struct Shape {
    pub seconds: u64,
    pub gap: u64,
    pub rpc_calls: u64,
    pub max_workers: u64,
    pub spare: u64,
    pub extra_groups: u64,
    pub open_ms: Option<u64>,
    pub outage: Option<(u64, u64)>,
    pub gateway: Option<(u64, u64, DropMode)>,
}

impl Shape {
    pub const PAGE: Self = Self {
        seconds: 60,
        gap: 15,
        rpc_calls: 2,
        max_workers: 6,
        spare: 1,
        extra_groups: 0,
        open_ms: None,
        outage: None,
        gateway: None,
    };
}

#[derive(Clone, Debug)]
pub struct Cell {
    pub name: String,
    pub provider: String,
    pub setup: String,
    pub engine: Engine,
    pub shape: Shape,
    pub min_answered: f64,
    pub samples: usize,
}

pub fn harness_site(host_js: &Path) -> Result<String, String> {
    let dir = std::env::temp_dir().join(format!("anon-rpc-bench-host-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let bundle = dir.join("host.js");
    let output = Command::new("bun")
        .args(["build", "--format=esm", "--target=browser", "--outfile"])
        .arg(&bundle)
        .arg(host_js)
        .output()
        .map_err(|e| format!("bun: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "bun build: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let mut site = Site::default();
    site.routes.insert(
        "/".into(),
        (
            "text/html;charset=utf-8",
            js::HARNESS_PAGE.as_bytes().to_vec(),
        ),
    );
    site.routes.insert(
        "/sample.js".into(),
        ("text/javascript", js::TRANSPORT_SAMPLE.as_bytes().to_vec()),
    );
    site.routes.insert(
        "/host.js".into(),
        (
            "text/javascript",
            std::fs::read(&bundle).map_err(|e| e.to_string())?,
        ),
    );
    let origin = serve(site, 0)?;
    let _ = std::fs::remove_dir_all(&dir);
    Ok(origin)
}

fn window_cap(provider: &str) -> usize {
    match provider {
        "nox" => WINDOW_CAP_NOX,
        _ => WINDOW_CAP_OTHER,
    }
}

#[derive(Debug, Default, PartialEq, Clone)]
pub struct Summary {
    pub calls: u32,
    pub answered: u32,
    pub workers: u32,
    pub dead_workers: u32,
    pub replaced: u32,
    pub skipped_exits: u64,
    pub after: (u32, u32),
    pub first_after: Option<f64>,
    pub errors: BTreeMap<String, u64>,
}

pub fn summarize(result: &Value, up_ms: Option<f64>) -> Summary {
    let mut summary = Summary::default();
    for call in result["calls"].as_array().map_or(&[][..], Vec::as_slice) {
        summary.calls += 1;
        let answered =
            !call["status"].is_null() && !call["doneAt"].is_null() && call["error"].is_null();
        if answered {
            summary.answered += 1;
        } else if !call["error"].is_null() {
            let key = call
                .pointer("/error/torKind")
                .and_then(Value::as_str)
                .or_else(|| call.pointer("/error/code").and_then(Value::as_str))
                .unwrap_or("other")
                .to_owned();
            *summary.errors.entry(key).or_default() += 1;
        }
        if let Some(up) = up_ms {
            if call["sentAt"].as_f64().is_some_and(|sent| sent >= up) {
                summary.after.0 += 1;
                if answered {
                    summary.after.1 += 1;
                }
            }
            if answered && let Some(done) = call["doneAt"].as_f64().filter(|done| *done >= up) {
                let since = (done - up) / 1000.0;
                summary.first_after =
                    Some(summary.first_after.map_or(since, |f: f64| f.min(since)));
            }
        }
    }
    for worker in result["workers"].as_array().map_or(&[][..], Vec::as_slice) {
        summary.workers += 1;
        if worker["sent"].as_u64().unwrap_or(0) > 0 && worker["answered"] == 0 {
            summary.dead_workers += 1;
        }
        if worker["closedBy"] == "harness" {
            summary.replaced += 1;
        }
    }
    summary.skipped_exits = result
        .pointer("/log/tls.exit.skipped")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    summary
}

pub fn verdict(cell: &Cell, summaries: &[Summary], broken: usize) -> (Verdict, String) {
    if summaries.is_empty() || broken > summaries.len() {
        return (
            Verdict::BenchBroken,
            format!("{broken} samples could not run"),
        );
    }
    let calls: u32 = summaries.iter().map(|s| s.calls).sum();
    let answered: u32 = summaries.iter().map(|s| s.answered).sum();
    let dead: u32 = summaries.iter().map(|s| s.dead_workers).sum();
    let workers: u32 = summaries.iter().map(|s| s.workers).sum();
    let replaced: u32 = summaries.iter().map(|s| s.replaced).sum();
    let skipped: u64 = summaries.iter().map(|s| s.skipped_exits).sum();
    let reason = format!(
        "{answered}/{calls} answered, {workers} workers, {dead} silent, {replaced} replaced, {skipped} exits skipped, broken {broken}"
    );
    if calls == 0 {
        return (Verdict::BenchBroken, reason);
    }
    if cell.shape.gateway.is_some() {
        let after: u32 = summaries.iter().map(|s| s.after.0).sum();
        let good: u32 = summaries.iter().map(|s| s.after.1).sum();
        let mut firsts: Vec<f64> = summaries.iter().filter_map(|s| s.first_after).collect();
        firsts.sort_by(f64::total_cmp);
        let unrecovered = summaries.iter().filter(|s| s.first_after.is_none()).count();
        let reason = format!(
            "{reason}; after the fault {good}/{after}, first answer worst {:.1} s, {unrecovered} of {} never answered",
            firsts.last().copied().unwrap_or(f64::NAN),
            summaries.len(),
        );
        let passed = unrecovered == 0 && after > 0 && share(good, after) >= cell.min_answered;
        return (if passed { Verdict::Pass } else { Verdict::Fail }, reason);
    }
    let passed = share(answered, calls) >= cell.min_answered;
    (if passed { Verdict::Pass } else { Verdict::Fail }, reason)
}

fn sample_args(env: &Env, cell: &Cell, gateway: &str) -> Value {
    let shape = &cell.shape;
    let idle_close_ms = match cell.provider.as_str() {
        "nym" => IDLE_CLOSE_NYM_MS,
        _ => IDLE_CLOSE_OTHER_MS,
    };
    json!({
        "id": cell.provider, "gateway": gateway, "asp": env.config.asp, "seconds": shape.seconds, "setup": cell.setup,
        "rpcCalls": shape.rpc_calls, "gap": shape.gap, "maxWorkers": shape.max_workers, "spare": shape.spare,
        "extraGroups": shape.extra_groups,
        "outageAt": shape.outage.map(|o| o.0), "outageFor": shape.outage.map(|o| o.1),
        "idleClose": idle_close_ms, "openMs": shape.open_ms,
        "callMs": CALL_MS, "readyMs": READY_MS,
    })
}

fn wait_harness(page: &Page) -> Result<(), String> {
    let began = Instant::now();
    // Bound: ends once the harness loads, or with an error after HARNESS_LOAD_LIMIT.
    while page.eval("typeof window.harness?.knownWorkerInit === 'function' && typeof window.__run === 'function'").ok() != Some(json!(true)) {
        if began.elapsed() > HARNESS_LOAD_LIMIT {
            return Err("the harness page didn't load".to_owned());
        }
        std::thread::sleep(HARNESS_POLL);
    }
    Ok(())
}

fn drive(
    page: &Page,
    relay: Option<&Relay>,
    shape: &Shape,
) -> Result<(Value, Option<f64>), String> {
    let t0 = Instant::now();
    let limit = Duration::from_secs(shape.seconds + RESULT_GRACE_S);
    let mut fault_down = false;
    let mut fault_up = false;
    let mut up_ms = None;
    // Bound: returns once the sample is done, or with an error once `limit` passes.
    loop {
        let state = page.eval("window.__state?.done ? window.__state : null");
        if matches!(&state, Ok(value) if !value.is_null()) {
            return state.map(|state| (state, up_ms));
        }
        if t0.elapsed() > limit {
            return Err(format!("no result in {} s", limit.as_secs()));
        }
        if let (Some(relay), Some((at, down, mode))) = (relay, shape.gateway) {
            let now = t0.elapsed().as_secs();
            if !fault_down && now >= at {
                relay.drop_now(mode);
                fault_down = true;
            }
            if !fault_up && now >= at + down {
                relay.restore();
                fault_up = true;
                up_ms = Some(t0.elapsed().as_secs_f64() * 1000.0);
            }
        }
        std::thread::sleep(DRIVE_POLL);
    }
}

fn one_sample(env: &Env, cell: &Cell, origin: &str) -> Result<Value, String> {
    let shape = &cell.shape;
    let relay = match shape.gateway {
        Some(_) => Some(Relay::start(&env.config.gateway)?),
        None => None,
    };
    let gateway = relay
        .as_ref()
        .map_or(env.config.gateway.as_str(), |r| r.address.as_str());
    let browser = Browser::launch(cell.engine)?;
    let result = (|| {
        let page = browser.new_page("() => {}", false)?;
        page.navigate(&format!("{origin}/"))?;
        wait_harness(&page)?;
        let args = sample_args(env, cell, gateway);
        page.eval(&format!("window.__run({args})"))?;
        let (state, up_ms) = drive(&page, relay.as_ref(), shape)?;
        if let Some(thrown) = state.get("thrown").and_then(Value::as_str) {
            return Err(format!("sample threw: {thrown}"));
        }
        let counts = relay.as_ref().map(Relay::counts);
        if shape.gateway.is_some() && counts.is_some_and(|c| c.1 == 0) {
            return Err("the gateway fault dropped no packets".to_owned());
        }
        let result = state.get("result").unwrap_or(&Value::Null);
        Ok(json!({ "result": result, "up_ms": up_ms, "relay": counts }))
    })();
    browser.close();
    result
}

pub fn run(env: &Env, origin: &str, cells: &[Cell]) -> Vec<Outcome> {
    crate::browser::LOOPBACK_ICE.store(true, std::sync::atomic::Ordering::SeqCst);
    let collected: Mutex<BTreeMap<usize, (Vec<Summary>, usize)>> = Mutex::new(BTreeMap::new());
    let began = Instant::now();
    let mut tasks: Vec<Keyed<'_>> = Vec::new();
    let most = cells.iter().map(|c| c.samples).max().unwrap_or(0);
    for sample in 0..most {
        for (index, cell) in cells.iter().enumerate() {
            if sample >= cell.samples {
                continue;
            }
            let collected = &collected;
            tasks.push(Keyed { key: cell.provider.clone(), run: Box::new(move || {
                let started = Instant::now();
                let result = one_sample(env, cell, origin);
                let base = json!({
                    "at": crate::env::unix_now(), "cell": cell.name, "provider": cell.provider, "setup": cell.setup,
                    "engine": cell.engine.name(), "sample": sample, "busy": env.busy.since(started),
                    "wall_s": started.elapsed().as_secs_f64(),
                });
                let mut map = locked(collected);
                let entry = map.entry(index).or_default();
                match result {
                    Ok(detail) => {
                        let summary = summarize(
                            detail.get("result").unwrap_or(&Value::Null),
                            detail.get("up_ms").and_then(Value::as_f64),
                        );
                        let mut line = base;
                        insert(&mut line, "detail", detail);
                        insert(&mut line, "summary", json!({ "calls": summary.calls, "answered": summary.answered, "after": summary.after, "first_after": summary.first_after, "workers": summary.workers, "dead": summary.dead_workers, "replaced": summary.replaced, "errors": summary.errors }));
                        env.record("transport", &line);
                        entry.0.push(summary);
                    }
                    Err(error) => {
                        let mut line = base;
                        insert(&mut line, "error", json!(error));
                        env.record("transport", &line);
                        entry.1 += 1;
                    }
                }
            }) });
        }
    }
    env.slots.run(&window_cap, tasks);
    let collected = taken(collected);
    cells
        .iter()
        .enumerate()
        .map(|(index, cell)| {
            let empty = (Vec::new(), 0);
            let (summaries, broken) = collected.get(&index).unwrap_or(&empty);
            let (verdict, reason) = verdict(cell, summaries, *broken);
            Outcome {
                lane: "transport".into(),
                cell: cell.name.clone(),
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

    fn cell(gateway: bool) -> Cell {
        let mut shape = Shape::PAGE;
        if gateway {
            shape.gateway = Some((30, 150, DropMode::Restart));
        }
        Cell {
            name: "c".into(),
            provider: "tor-js".into(),
            setup: "current".into(),
            engine: Engine::Chrome,
            shape,
            min_answered: 0.9,
            samples: 1,
        }
    }

    fn result() -> Value {
        json!({
            "calls": [
                {"id":"c0","group":"public:asp","label":"assets-stats","sentAt":3,"worker":0,"headAt":2410,"doneAt":2412,"status":200,"error":null},
                {"id":"c1","group":"public:rpc","label":"block","sentAt":30010,"worker":0,"headAt":null,"doneAt":115_011,"status":null,"error":{"name":"AnonRpcError","code":"timeout","torKind":null,"exit":false,"message":"the call timed out"}},
                {"id":"c2","group":"public:rpc","label":"block","sentAt":185_000,"worker":0,"headAt":188_000,"doneAt":188_100,"status":200,"error":null},
                {"id":"c3","group":"public:asp","label":"statistics","sentAt":200_000,"worker":0,"headAt":null,"doneAt":205_000,"status":null,"error":{"code":"tor","torKind":"RemoteStreamError","exit":true,"message":"x"}}
            ],
            "workers": [
                {"n":0,"sent":4,"answered":2,"closedBy":null},
                {"n":1,"sent":2,"answered":0,"closedBy":"harness"}
            ],
            "log": {"tls.exit.skipped": 3}
        })
    }

    #[test]
    fn reads_a_sample_around_its_fault() {
        let summary = summarize(&result(), Some(180_000.0));
        assert_eq!(summary.calls, 4);
        assert_eq!(summary.answered, 2);
        assert_eq!(summary.after, (2, 1));
        assert_eq!(summary.first_after, Some(8.1));
        assert_eq!(summary.workers, 2);
        assert_eq!(summary.dead_workers, 1);
        assert_eq!(summary.replaced, 1);
        assert_eq!(summary.skipped_exits, 3);
        assert_eq!(summary.errors.get("RemoteStreamError"), Some(&1));
        assert_eq!(summary.errors.get("timeout"), Some(&1));
    }

    #[test]
    fn a_worker_that_never_answered_after_the_fault_fails_the_cell() {
        let good = summarize(&result(), Some(180_000.0));
        let stuck = Summary {
            calls: 30,
            answered: 10,
            after: (10, 0),
            first_after: None,
            ..Summary::default()
        };
        assert_eq!(verdict(&cell(true), &[good, stuck], 0).0, Verdict::Fail);
    }

    #[test]
    fn no_samples_is_broken_and_low_answers_fail() {
        assert_eq!(verdict(&cell(false), &[], 3).0, Verdict::BenchBroken);
        let low = Summary {
            calls: 10,
            answered: 5,
            ..Summary::default()
        };
        assert_eq!(verdict(&cell(false), &[low], 0).0, Verdict::Fail);
        let high = Summary {
            calls: 10,
            answered: 10,
            ..Summary::default()
        };
        let highs = [high];
        assert_eq!(verdict(&cell(false), &highs, 0).0, Verdict::Pass);
        assert_eq!(verdict(&cell(false), &highs, 2).0, Verdict::BenchBroken);
    }
}
