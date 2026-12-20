use std::{path::Path, sync::Arc, time::Duration};

use anon_rpc::{Body, HttpRpcProvider, RequestFields, RpcProvider};
use anon_rpc_wire::{
    BufferedRequest, PoolGroup, PoolInit, ReplacingInit, RequestHead, SpecifierInit, TorInit,
    WireError, WorkerSettings, log_arg, value,
};
use http::Request;
use http_body_util::BodyExt as _;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};

fn vectors() -> Value {
    serde_json::from_str(include_str!("../vectors/conversions.json")).unwrap()
}

fn cases<'a>(vectors: &'a Value, group: &str) -> &'a [Value] {
    let cases = vectors[group].as_array().unwrap();
    assert!(!cases.is_empty(), "{group} has no cases");
    cases
}

fn decoded<T: DeserializeOwned>(json: &Value) -> T {
    serde_json::from_value(json.clone()).unwrap()
}

fn refused(case: &Value, error: &WireError) {
    assert_eq!(error.code().as_str(), case["error"], "{}", case["name"]);
    if let Some(message) = case["message"].as_str() {
        assert_eq!(error.message(), message, "{}", case["name"]);
    }
}

fn delivered<T>(case: &Value, request: &Request<T>) {
    assert_eq!(
        request.method().as_str(),
        case["method"],
        "{}",
        case["name"]
    );
    let fields = request.extensions().get::<RequestFields>();
    let expected = match &case["fields"] {
        Value::Null => None,
        fields => match value(fields).unwrap() {
            anon_rpc::Value::Map(entries) => Some(RequestFields(entries)),
            _ => panic!("{}: fields are not a map", case["name"]),
        },
    };
    assert_eq!(fields, expected.as_ref(), "{}", case["name"]);
}

#[test]
fn malformed_documents() {
    let vectors = vectors();
    for case in cases(&vectors, "parse") {
        let what = case["what"].as_str().unwrap();
        let document = case["document"].as_str().unwrap();
        let error = anon_rpc_wire::parse::<RequestHead>(document.as_bytes(), what).unwrap_err();
        assert_eq!(error.code().as_str(), case["code"], "{}", case["name"]);
        let starts = case["message_starts"].as_str().unwrap();
        assert!(error.message().starts_with(starts), "{}", case["name"]);
        let omits = case["message_omits"].as_str().unwrap();
        assert!(!error.message().contains(omits), "{}", case["name"]);
    }
}

#[test]
fn request_heads() {
    let vectors = vectors();
    for case in cases(&vectors, "request_head") {
        let head: RequestHead = decoded(&case["head"]);
        match head.request(Body::empty()) {
            Ok(request) if case["error"].is_null() => delivered(case, &request),
            Err(error) if !case["error"].is_null() => refused(case, &error),
            outcome => panic!("{}: {:?}", case["name"], outcome.map(|_| ())),
        }
    }
}

#[test]
fn buffered_requests() {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .build()
        .unwrap();
    let vectors = vectors();
    for case in cases(&vectors, "buffered_request") {
        let buffered: BufferedRequest = decoded(&case["request"]);
        match buffered.request() {
            Ok(request) if case["error"].is_null() => {
                delivered(case, &request);
                let body = runtime.block_on(request.into_body().collect()).unwrap();
                assert_eq!(
                    body.to_bytes(),
                    case["body"].as_str().unwrap(),
                    "{}",
                    case["name"]
                );
            }
            Err(error) if !case["error"].is_null() => refused(case, &error),
            outcome => panic!("{}: {:?}", case["name"], outcome.map(|_| ())),
        }
    }
}

#[test]
fn pool_options() {
    let vectors = vectors();
    for case in cases(&vectors, "pool_options") {
        let init: PoolInit = decoded(&case["init"]);
        match init.options() {
            Ok(options) if case["error"].is_null() => {
                assert_eq!(
                    options.max_workers,
                    usize::try_from(case["max_workers"].as_u64().unwrap()).unwrap()
                );
                assert_eq!(
                    options.spare,
                    usize::try_from(case["spare"].as_u64().unwrap()).unwrap()
                );
                let timeout = case["call_timeout_us"].as_u64().map(Duration::from_micros);
                assert_eq!(options.call_timeout, timeout, "{}", case["name"]);
            }
            Err(error) if !case["error"].is_null() => refused(case, &error),
            outcome => panic!("{}: {:?}", case["name"], outcome.map(|_| ())),
        }
    }
}

#[test]
fn replacing_options_and_group_idle_close() {
    let vectors = vectors();
    for case in cases(&vectors, "replacing_options") {
        let init: ReplacingInit = decoded(&case["init"]);
        refused(case, &init.options().unwrap_err());
    }
    for case in cases(&vectors, "group_idle_close") {
        let group: PoolGroup = decoded(&case["group"]);
        refused(case, &group.idle_close().unwrap_err());
    }
}

#[test]
fn default_directories() {
    let vectors = vectors();
    for case in cases(&vectors, "tor_directories") {
        let config = decoded::<TorInit>(&case["init"]).config();
        let state = Path::new(case["state_dir"].as_str().unwrap());
        assert_eq!(config.state_dir, state, "{}", case["name"]);
        let cache = Path::new(case["cache_dir"].as_str().unwrap());
        assert_eq!(config.cache_dir, cache, "{}", case["name"]);
    }
    for case in cases(&vectors, "bundle_storage") {
        let settings: WorkerSettings = decoded(&case["settings"]);
        let storage = Path::new(case["storage_dir"].as_str().unwrap());
        assert_eq!(
            settings.bundle_init().unwrap().storage_dir,
            storage,
            "{}",
            case["name"]
        );
    }
}

fn nested(wrap: &str, depth: u64) -> Value {
    let mut nested = Value::Null;
    for _ in 0..depth {
        nested = match wrap {
            "array" => json!([nested]),
            tag => json!({ tag: [["k", nested]] }),
        };
    }
    nested
}

#[test]
fn nesting() {
    let vectors = vectors();
    for case in cases(&vectors, "nesting") {
        let json = nested(
            case["wrap"].as_str().unwrap(),
            case["depth"].as_u64().unwrap(),
        );
        let outcome = match case["kind"].as_str() {
            Some("value") => value(&json).map(|_| ()),
            Some("log_arg") => log_arg(&json).map(|_| ()),
            _ => panic!("{}: unknown kind", case["name"]),
        };
        match outcome {
            Ok(()) => assert_eq!(case["accepted"], true, "{}", case["name"]),
            Err(error) => {
                assert_eq!(case["accepted"], false, "{}", case["name"]);
                assert_eq!(error.code().as_str(), "unsupported", "{}", case["name"]);
            }
        }
    }
}

#[test]
fn specifier_inits() {
    let vectors = vectors();
    let provider: Arc<dyn RpcProvider> = Arc::new(HttpRpcProvider::new("http://127.0.0.1:1"));
    for case in cases(&vectors, "specifier_init") {
        let init: SpecifierInit = decoded(&case["init"]);
        match init.worker_init(provider.clone()) {
            Ok(_) if case["error"].is_null() => {}
            Err(error) if !case["error"].is_null() => refused(case, &error),
            outcome => panic!("{}: {:?}", case["name"], outcome.map(|_| ())),
        }
    }
}
