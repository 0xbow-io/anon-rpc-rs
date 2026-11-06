//! Native Arti in this process, with no device: a cold client, its bootstrap, and a
//! page's shape of calls through a replacing worker, as the app's native path sends
//! them. This answers how often it works. The binding and the app's path are the
//! device lanes' question.

use crate::env::{Env, at_once};
use crate::verdict::{Outcome, Verdict};
use anon_rpc::{
    AnonRpcWorker, Body, ReplacingOptions, RequestFields, TorConfig, Value as AnonValue,
};
use http_body_util::BodyExt as _;
use serde_json::{Value, json};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub struct Plan {
    pub samples: usize,
    pub at_once: usize,
    pub rounds: usize,
    pub asp: String,
}

const CALL: Duration = Duration::from_secs(85);
const READY: Duration = Duration::from_secs(180);

async fn call(worker: &AnonRpcWorker, key: &str, url: &str, post: Option<&'static str>) -> Value {
    let began = Instant::now();
    let builder = match post {
        Some(_) => http::Request::post(url).header("content-type", "application/json"),
        None => http::Request::get(url).header("accept", "application/json"),
    };
    let mut request = match builder.body(post.map_or_else(Body::empty, Body::from)) {
        Ok(request) => request,
        Err(error) => return json!({ "ok": false, "error": error.to_string() }),
    };
    request.extensions_mut().insert(RequestFields(vec![(
        "anonOptions".into(),
        AnonValue::Map(vec![(
            "isolationKey".into(),
            AnonValue::String(key.to_owned()),
        )]),
    )]));
    let answered = async {
        let response = worker
            .fetch(request)
            .await
            .map_err(|e| (e.code(), e.to_string()))?;
        let status = response.status().as_u16();
        response
            .into_body()
            .collect()
            .await
            .map_err(|e| (e.code(), e.to_string()))?;
        Ok::<_, (anon_rpc::ErrorCode, String)>(status)
    };
    match answered.await {
        Ok(status) => {
            json!({ "key": key, "ok": true, "status": status, "ms": began.elapsed().as_millis() as u64 })
        }
        Err((code, error)) => {
            json!({ "key": key, "ok": false, "code": format!("{code:?}"), "error": error, "ms": began.elapsed().as_millis() as u64 })
        }
    }
}

fn sample(plan: &Plan, index: usize) -> Result<Value, String> {
    let dir = std::env::temp_dir().join(format!(
        "anon-rpc-bench-arti-{}-{index}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .map_err(|e| e.to_string())?;
    let config = TorConfig {
        state_dir: dir.join("state"),
        cache_dir: dir.join("cache"),
    };
    let result = runtime.block_on(async {
        let mut options = ReplacingOptions::default();
        options.call_timeout = Some(CALL);
        options.ready_timeout = Some(READY);
        let worker = AnonRpcWorker::replacing(move || AnonRpcWorker::tor(config.clone()), options);
        let began = Instant::now();
        let mut calls = Vec::new();
        let mut first = None;
        let rpc = "https://ethereum-rpc.publicnode.com";
        let body = r#"{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}"#;
        let stats = format!("{}/global/public/statistics", plan.asp);
        let prices = format!("{}/global/public/token-prices", plan.asp);
        for round in 0..plan.rounds {
            let (a, b, c) = tokio::join!(
                call(&worker, "public:rpc", rpc, Some(body)),
                call(&worker, "public:asp", &stats, None),
                call(&worker, "public:prices", &prices, None),
            );
            if first.is_none() && (a["ok"] == true || b["ok"] == true || c["ok"] == true) {
                first = Some(began.elapsed().as_secs_f64());
            }
            calls.extend([a, b, c]);
            if round + 1 < plan.rounds {
                tokio::time::sleep(Duration::from_secs(2)).await;
            }
        }
        worker.close();
        json!({ "first_answer_s": first, "calls": calls, "wall_s": began.elapsed().as_secs_f64() })
    });
    drop(runtime);
    let _ = std::fs::remove_dir_all(&dir);
    Ok(result)
}

/// Each sample as (calls answered, calls sent, first answer in seconds).
pub fn verdict(samples: &[(u64, u64, Option<f64>)], broken: usize) -> (Verdict, String) {
    if samples.is_empty() || broken > samples.len() {
        return (
            Verdict::BenchBroken,
            format!("{broken} samples could not run"),
        );
    }
    let good: u64 = samples.iter().map(|s| s.0).sum();
    let sent: u64 = samples.iter().map(|s| s.1).sum();
    let silent = samples.iter().filter(|s| s.0 == 0).count();
    let mut firsts: Vec<f64> = samples.iter().filter_map(|s| s.2).collect();
    firsts.sort_by(f64::total_cmp);
    let reason = format!(
        "{} samples, broken {broken}: {good}/{sent} calls, {silent} silent, first answer median {:.1} s worst {:.1} s",
        samples.len(),
        super::median(&firsts).unwrap_or(f64::NAN),
        firsts.last().copied().unwrap_or(f64::NAN),
    );
    if silent > 0 || (good as f64) < 0.9 * sent as f64 {
        return (Verdict::Fail, reason);
    }
    (Verdict::Pass, reason)
}

pub fn run(env: &Env, plan: &Plan) -> Outcome {
    let began = Instant::now();
    let collected = Mutex::new(Vec::new());
    let broken = Mutex::new(0usize);
    let tasks: Vec<Box<dyn FnOnce() + Send + '_>> = (0..plan.samples)
        .map(|index| {
            let (collected, broken) = (&collected, &broken);
            Box::new(move || {
                let started = Instant::now();
                let result = sample(plan, index);
                match result {
                    Ok(value) => {
                        let calls = value["calls"].as_array().map_or(&[][..], Vec::as_slice);
                        let good = calls.iter().filter(|c| c["ok"] == true).count() as u64;
                        collected.lock().unwrap().push((good, calls.len() as u64, value["first_answer_s"].as_f64()));
                        env.record("arti", &json!({ "at": crate::env::unix_now(), "sample": index, "at_once": plan.at_once, "busy": env.busy.since(started), "detail": value }));
                    }
                    Err(error) => {
                        *broken.lock().unwrap() += 1;
                        env.record("arti", &json!({ "at": crate::env::unix_now(), "sample": index, "error": error }));
                    }
                }
            }) as Box<dyn FnOnce() + Send + '_>
        })
        .collect();
    at_once(plan.at_once, tasks);
    let (verdict, reason) = verdict(
        &collected.into_inner().unwrap(),
        broken.into_inner().unwrap(),
    );
    Outcome {
        lane: "arti".into(),
        cell: "arti in process".into(),
        verdict,
        reason,
        wall_s: began.elapsed().as_secs_f64(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_silent_client_fails() {
        assert_eq!(verdict(&[(9, 9, Some(20.0))], 0).0, Verdict::Pass);
        assert_eq!(
            verdict(&[(9, 9, Some(20.0)), (0, 9, None)], 0).0,
            Verdict::Fail
        );
        assert_eq!(verdict(&[], 1).0, Verdict::BenchBroken);
    }
}
