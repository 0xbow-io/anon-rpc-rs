mod support;

use std::{path::Path, time::Duration};

use anon_rpc::{Body, RequestFields};
use anon_rpc_wire::{
    BodyForm, BufferedRequest, BufferedResponse, BufferedView, PoolGroup, PoolInit, ReplacingInit,
    RequestHead, TorInit, WireError, WorkerStart, log_arg, value,
};
use json::{Value, json};

fn vectors() -> Value {
    json::from_str(include_str!("../vectors/conversions.json")).unwrap()
}

fn cases<'a>(vectors: &'a Value, group: &str) -> &'a [Value] {
    let cases = vectors[group].as_array().unwrap();
    assert!(!cases.is_empty(), "{group} has no cases");
    cases
}

fn decoded<T: json::Decode>(json: &Value) -> T {
    json::from_value(json.clone()).unwrap()
}

fn refused(case: &Value, error: &WireError) {
    assert_eq!(error.code().as_str(), case["error"], "{}", case["name"]);
    if let Some(message) = case["message"].as_str() {
        assert_eq!(error.message(), message, "{}", case["name"]);
    }
}

fn delivered(case: &Value, request: &anon_rpc::Request) {
    assert_eq!(request.method.as_str(), case["method"], "{}", case["name"]);
    let fields = request.fields.as_ref();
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
    let vectors = vectors();
    for case in cases(&vectors, "buffered_request") {
        let buffered: BufferedRequest = decoded(&case["request"]);
        match buffered.request() {
            Ok(request) if case["error"].is_null() => {
                delivered(case, &request);
                let body = support::block_on(request.body.bytes()).unwrap();
                assert_eq!(
                    body.as_slice(),
                    case["body"].as_str().unwrap().as_bytes(),
                    "{}",
                    case["name"]
                );
            }
            Err(error) if !case["error"].is_null() => refused(case, &error),
            outcome => panic!("{}: {:?}", case["name"], outcome.map(|_| ())),
        }
    }
}

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap())
        .collect()
}

#[test]
fn buffered_responses() {
    let vectors = vectors();
    let parts = anon_rpc::Parts {
        status: 200,
        headers: anon_rpc::Headers::new(),
        url: "https://rpc.example/".to_owned(),
    };
    for case in cases(&vectors, "buffered_response") {
        let form = match case["form"].as_str().unwrap() {
            "text" => BodyForm::Text,
            _ => BodyForm::Base64,
        };
        let response =
            BufferedResponse::in_form(&parts, hex(case["body_hex"].as_str().unwrap()), form);
        let expected: BufferedResponse = decoded(&case["response"]);
        assert_eq!(response, expected, "{}", case["name"]);
        let rendered = anon_rpc_wire::render(&response);
        let room = anon_rpc_wire::Document::room(&response);
        assert_eq!(
            rendered.capacity(),
            room,
            "{}: the writer grew",
            case["name"]
        );
        assert_eq!(
            json::from_slice::<Value>(&rendered).unwrap(),
            case["response"],
            "{}",
            case["name"]
        );
        let view = BufferedView::in_form(&parts, hex(case["body_hex"].as_str().unwrap()), form);
        let viewed = anon_rpc_wire::render(&view);
        assert_eq!(viewed, rendered, "{}: the view renders apart", case["name"]);
        assert_eq!(
            viewed.capacity(),
            anon_rpc_wire::Document::room(&view),
            "{}: the view's writer grew",
            case["name"]
        );
    }
}

#[test]
fn buffered_documents() {
    let vectors = vectors();
    for case in cases(&vectors, "buffered_document") {
        let document = case["document"].as_str().unwrap();
        let error =
            anon_rpc_wire::parse::<BufferedRequest>(document.as_bytes(), "buffered request")
                .unwrap_err();
        assert_eq!(error.code().as_str(), case["code"], "{}", case["name"]);
        let starts = case["message_starts"].as_str().unwrap();
        assert!(error.message().starts_with(starts), "{}", case["name"]);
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
        let init = decoded::<TorInit>(&case["init"]);
        let state = Path::new(case["state_dir"].as_str().unwrap());
        assert_eq!(init.state_dir(), state, "{}", case["name"]);
        let cache = Path::new(case["cache_dir"].as_str().unwrap());
        assert_eq!(init.cache_dir(), cache, "{}", case["name"]);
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
fn refused_starts() {
    let vectors = vectors();
    for case in cases(&vectors, "refused_starts") {
        let start: WorkerStart = decoded(&case["start"]);
        match start.starter() {
            Err(error) => refused(case, &error),
            Ok(_) => panic!("{}: started", case["name"]),
        }
    }
}
