use crate::env::{Env, at_once, gathered};
use crate::verdict::{Outcome, Verdict};
use anon_rpc::{
    AnonRpcWorker, Body, ReplacingOptions, RequestFields, TorConfig, Value as AnonValue,
};
use http_body_util::BodyExt as _;
use serde_json::{Value, json};
use std::time::{Duration, Instant};

pub struct Plan {
    pub samples: usize,
    pub at_once: usize,
    pub rounds: usize,
    pub asp: String,
}

const CALL: Duration = Duration::from_secs(85);
const READY: Duration = Duration::from_secs(180);
const ROUND_GAP: Duration = Duration::from_secs(2);
const ANSWERED_SHARE_MIN: f64 = 0.9;
const RPC_URL: &str = "https://ethereum-rpc.publicnode.com";
const RPC_CHAIN_ID_BODY: &str = r#"{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}"#;

fn answered(call: &Value) -> bool {
    call.get("ok").and_then(Value::as_bool) == Some(true)
}

fn count_u32(count: usize) -> u32 {
    u32::try_from(count).unwrap_or(u32::MAX)
}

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
    let result = answered.await;
    let elapsed_ms = u64::try_from(began.elapsed().as_millis()).unwrap_or(u64::MAX);
    match result {
        Ok(status) => {
            json!({ "key": key, "ok": true, "status": status, "ms": elapsed_ms })
        }
        Err((code, error)) => {
            json!({ "key": key, "ok": false, "code": format!("{code:?}"), "error": error, "ms": elapsed_ms })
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
        let stats = format!("{}/global/public/statistics", plan.asp);
        let prices = format!("{}/global/public/token-prices", plan.asp);
        for round in 0..plan.rounds {
            let (a, b, c) = tokio::join!(
                call(&worker, "public:rpc", RPC_URL, Some(RPC_CHAIN_ID_BODY)),
                call(&worker, "public:asp", &stats, None),
                call(&worker, "public:prices", &prices, None),
            );
            if first.is_none() && [&a, &b, &c].into_iter().any(answered) {
                first = Some(began.elapsed().as_secs_f64());
            }
            calls.extend([a, b, c]);
            if round + 1 < plan.rounds {
                tokio::time::sleep(ROUND_GAP).await;
            }
        }
        worker.close();
        json!({ "first_answer_s": first, "calls": calls, "wall_s": began.elapsed().as_secs_f64() })
    });
    drop(runtime);
    let _ = std::fs::remove_dir_all(&dir);
    Ok(result)
}

pub fn verdict(samples: &[(u32, u32, Option<f64>)], broken: usize) -> (Verdict, String) {
    if samples.is_empty() || broken > samples.len() {
        return (
            Verdict::BenchBroken,
            format!("{broken} samples could not run"),
        );
    }
    let good: u32 = samples.iter().map(|s| s.0).sum();
    let sent: u32 = samples.iter().map(|s| s.1).sum();
    let silent = samples.iter().filter(|s| s.0 == 0).count();
    let mut firsts: Vec<f64> = samples.iter().filter_map(|s| s.2).collect();
    firsts.sort_by(f64::total_cmp);
    let reason = format!(
        "{} samples, broken {broken}: {good}/{sent} calls, {silent} silent, first answer median {:.1} s worst {:.1} s",
        samples.len(),
        super::median(&firsts).unwrap_or(f64::NAN),
        firsts.last().copied().unwrap_or(f64::NAN),
    );
    if silent > 0 || f64::from(good) < ANSWERED_SHARE_MIN * f64::from(sent) {
        return (Verdict::Fail, reason);
    }
    (Verdict::Pass, reason)
}

pub fn run(env: &Env, plan: &Plan) -> Outcome {
    let began = Instant::now();
    let results = gathered(|results| {
        let tasks: Vec<Box<dyn FnOnce() + Send + '_>> = (0..plan.samples)
            .map(|index| {
                Box::new(move || {
                    let started = Instant::now();
                    let result = sample(plan, index);
                    match result {
                        Ok(value) => {
                            let calls = value.get("calls").and_then(Value::as_array).map_or(&[][..], Vec::as_slice);
                            let good = count_u32(calls.iter().filter(|c| answered(c)).count());
                            let first_s = value.get("first_answer_s").and_then(Value::as_f64);
                            let _ = results.send(Some((good, count_u32(calls.len()), first_s)));
                            env.record("arti", &json!({ "at": crate::env::unix_now(), "sample": index, "at_once": plan.at_once, "busy": env.busy.since(started), "detail": value }));
                        }
                        Err(error) => {
                            let _ = results.send(None);
                            env.record("arti", &json!({ "at": crate::env::unix_now(), "sample": index, "error": error }));
                        }
                    }
                }) as Box<dyn FnOnce() + Send + '_>
            })
            .collect();
        at_once(plan.at_once, tasks);
    });
    let broken = results.iter().filter(|result| result.is_none()).count();
    let collected: Vec<_> = results.into_iter().flatten().collect();
    let (verdict, reason) = verdict(&collected, broken);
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
    use serde_json::Value;

    use super::verdict;

    fn count(value: &Value) -> u32 {
        u32::try_from(value.as_u64().unwrap()).unwrap()
    }

    #[test]
    fn a_silent_client_fails() {
        let vectors: Value = serde_json::from_str(include_str!("../../vectors/arti.json")).unwrap();
        let cases = vectors["verdict"].as_array().unwrap();
        assert!(!cases.is_empty(), "arti.json has no verdict cases");
        for case in cases {
            let samples: Vec<(u32, u32, Option<f64>)> = case["samples"]
                .as_array()
                .unwrap()
                .iter()
                .map(|sample| (count(&sample[0]), count(&sample[1]), sample[2].as_f64()))
                .collect();
            let broken = usize::try_from(case["broken"].as_u64().unwrap()).unwrap();
            let got = verdict(&samples, broken).0;
            assert_eq!(
                got.name(),
                case["verdict"].as_str().unwrap(),
                "{}",
                case["name"]
            );
        }
    }
}
