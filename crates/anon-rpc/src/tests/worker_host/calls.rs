//! The call contract: order, queueing, aborts, close, and header fields.

use std::time::Duration;

use http_body_util::BodyExt as _;

use super::{ask, guest, next_log, promptly};
use crate::{
    AnonRpcWorker, BundleInit, ErrorCode, RequestFields, Value, WorkerPool, WorkerPoolOptions,
    tests::{get, read_text},
};

const HEADER_ECHO: &str = include_str!("../fixtures/header-echo-worker.js");
const HEADER_CASES: &str = include_str!("../fixtures/header-cases.json");

#[tokio::test]
async fn delivers_calls_in_order_and_queues_them_before_readiness() {
    let guest = guest(
        r#"
(async () => {
  // Accept the first call before signalling readiness.
  const first = await anonRpcWorker.acceptCall();
  first.respond({ status: 200, headers: [], body: new TextEncoder().encode("before ready") });
  anonRpcWorker.signalReady();
  await new Promise((resolve) => setTimeout(resolve, 100));
  let n = 0;
  for (;;) {
    const call = await anonRpcWorker.acceptCall();
    call.respond({ status: 200, headers: [], body: new TextEncoder().encode(`${n++} ${call.url}`) });
  }
})();
"#,
    );
    let worker = &guest.worker;
    assert_eq!(ask(worker, "http://a.invalid/").await, "before ready");
    promptly(worker.ready()).await.unwrap();
    let (a, b, c) = tokio::join!(
        ask(worker, "http://a.invalid/"),
        ask(worker, "http://b.invalid/"),
        ask(worker, "http://c.invalid/"),
    );
    assert_eq!(
        [a, b, c],
        [
            "0 http://a.invalid/",
            "1 http://b.invalid/",
            "2 http://c.invalid/"
        ]
    );
}

#[tokio::test]
async fn honours_the_call_contract() {
    let guest = guest(
        r#"
(async () => {
  // An aborted accept consumes nothing.
  const abort = new AbortController();
  const pending = anonRpcWorker.acceptCall({ signal: abort.signal });
  await new Promise((resolve) => setTimeout(resolve, 50));
  abort.abort();
  const aborted = await pending.then(() => "consumed", (e) => e.name);
  anonRpcWorker.signalReady();
  for (;;) {
    const call = await anonRpcWorker.acceptCall();
    const path = new URL(call.url).pathname;
    if (path === "/aborted") {
      call.respond({ status: 200, headers: [], body: new TextEncoder().encode(aborted) });
    } else if (path === "/twice") {
      call.respond({ status: 200, headers: [], body: new TextEncoder().encode("once") });
      try { call.respond({ status: 200, headers: [], body: new Uint8Array() }); anonRpcWorker.log.info("second respond accepted"); }
      catch (e) { anonRpcWorker.log.info("second respond threw"); }
    } else if (path === "/reject") {
      const cyclic = {};
      cyclic.self = cyclic;
      call.respond(Promise.reject(Object.assign(new Error("chain not served"), {
        code: "unsupported-chain", torKind: "RemoteStreamError", retryable: true,
        bytes: new Uint8Array([1, 2]), nested: { at: [-0, NaN] }, fn() {}, cyclic, at: new Date(0),
      })));
    } else if (path === "/hold") {
      call.requestInit.signal.addEventListener("abort", () => anonRpcWorker.log.info("call aborted"));
      anonRpcWorker.log.info("call held");
    }
  }
})();
"#,
    );
    let worker = &guest.worker;
    promptly(worker.ready()).await.unwrap();
    assert_eq!(ask(worker, "http://x.invalid/aborted").await, "AbortError");

    assert_eq!(ask(worker, "http://x.invalid/twice").await, "once");
    assert_eq!(next_log(worker).await, "second respond threw");

    let error = promptly(worker.fetch(get("http://x.invalid/reject")))
        .await
        .unwrap_err();
    assert_eq!(error.worker_code(), Some("unsupported-chain"));
    // Every other plain-valued property crosses as a detail (§8), and the
    // function, the cyclic object and the Date, which are not plain, do not.
    let details: Vec<_> = error
        .details()
        .iter()
        .map(|(k, v)| (k.as_str(), v))
        .collect();
    assert_eq!(details.len(), 4, "{details:?}");
    assert_eq!(
        details[0],
        ("torKind", &Value::String("RemoteStreamError".into()))
    );
    assert_eq!(details[1], ("retryable", &Value::Bool(true)));
    assert_eq!(details[2], ("bytes", &Value::Bytes(vec![1, 2])));
    let Value::Map(nested) = details[3].1 else {
        panic!("{details:?}")
    };
    let Value::Array(at) = &nested[0].1 else {
        panic!("{nested:?}")
    };
    assert!(
        matches!(at[..], [Value::Number(z), Value::Number(n)] if z == 0.0 && z.is_sign_negative() && n.is_nan())
    );
    assert_eq!(error.code(), ErrorCode::InternalError);
    assert_eq!(error.to_string(), "chain not served");

    let held = tokio::spawn({
        let worker = worker.clone();
        async move { worker.fetch(get("http://x.invalid/hold")).await }
    });
    assert_eq!(next_log(worker).await, "call held");
    held.abort();
    assert_eq!(next_log(worker).await, "call aborted");
}

#[tokio::test]
async fn close_fails_in_flight_calls_and_bodies() {
    let guest = guest(
        r#"
(async () => {
  anonRpcWorker.signalReady();
  for (;;) {
    const call = await anonRpcWorker.acceptCall();
    if (call.url.endsWith("/hold")) continue;
    call.respond({
      status: 200,
      headers: [],
      body: new ReadableStream({ start(c) { c.enqueue(new TextEncoder().encode("partial")); } }),
    });
  }
})();
"#,
    );
    let worker = &guest.worker;
    let response = promptly(worker.fetch(get("http://x.invalid/stream")))
        .await
        .unwrap();
    let mut body = response.into_body();
    let first = promptly(body.frame()).await.unwrap().unwrap();
    assert_eq!(first.into_data().unwrap(), "partial");
    let held = tokio::spawn({
        let worker = worker.clone();
        async move { worker.fetch(get("http://x.invalid/hold")).await }
    });
    tokio::time::sleep(Duration::from_millis(50)).await;

    worker.close();
    let error = promptly(held).await.unwrap().unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
    let error = promptly(body.frame()).await.unwrap().unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
}

/// The `[name, value]` pairs of a JSON array of them.
fn pairs(json: &serde_json::Value) -> Vec<(String, String)> {
    json.as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            (
                pair[0].as_str().unwrap().to_owned(),
                pair[1].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

#[tokio::test]
async fn header_fields_keep_their_order_and_repeats_in_both_directions() {
    let cases: serde_json::Value = serde_json::from_str(HEADER_CASES).unwrap();
    let guest = guest(HEADER_ECHO);
    for case in cases["cases"].as_array().unwrap() {
        let mut request = get("https://echo.test/");
        for (name, value) in pairs(&case["request"]) {
            request.headers_mut().append(
                http::HeaderName::from_bytes(name.as_bytes()).unwrap(),
                value.parse().unwrap(),
            );
        }
        request
            .headers_mut()
            .append("x-respond", case["response"].to_string().parse().unwrap());
        let response = promptly(guest.worker.fetch(request)).await.unwrap();
        let ordered: Vec<(String, String)> = response
            .headers()
            .iter()
            .map(|(name, value)| (name.to_string(), value.to_str().unwrap().to_owned()))
            .collect();
        assert_eq!(ordered, pairs(&case["ordered"]), "{}", case["name"]);
        let received: serde_json::Value = serde_json::from_str(&read_text(response).await).unwrap();
        assert_eq!(
            pairs(&received),
            pairs(&case["received"]),
            "{}",
            case["name"]
        );
    }
}

#[tokio::test]
async fn delivers_forwarded_entries_beside_the_request_members() {
    let guest = guest(&super::serving(
        r#"(call) => {
  const init = call.requestInit;
  const own = Object.keys(init).filter((k) => !["method", "headers", "redirect", "signal", "body"].includes(k));
  const { nested } = init;
  return JSON.stringify({
    method: init.method,
    own,
    key: init.anonOptions.isolationKey,
    bytes: Array.from(init.bytes),
    isBytes: init.bytes instanceof Uint8Array,
    buffer: init.buffer instanceof ArrayBuffer && Array.from(new Uint8Array(init.buffer)),
    nested: [Object.hasOwn(nested, "u") && nested.u === undefined, Number.isNaN(nested.nan), nested.inf, Object.is(nested.zero, -0), nested.list],
    proto: Object.getPrototypeOf(init) === Object.prototype && Object.hasOwn(init, "__proto__"),
  });
}"#,
    ));
    let mut request = get("http://a.invalid/");
    let options = |key: &str| Value::Map(vec![("isolationKey".into(), Value::String(key.into()))]);
    request.extensions_mut().insert(RequestFields(vec![
        ("anonOptions".into(), options("old")),
        ("bytes".into(), Value::Bytes(vec![1, 2])),
        ("buffer".into(), Value::ArrayBuffer(vec![3])),
        (
            "nested".into(),
            Value::Map(vec![
                ("u".into(), Value::Undefined),
                ("nan".into(), Value::Number(f64::NAN)),
                ("inf".into(), Value::Number(f64::NEG_INFINITY)),
                ("zero".into(), Value::Number(-0.0)),
                (
                    "list".into(),
                    Value::Array(vec![Value::Null, Value::Bool(true), Value::Number(3.0)]),
                ),
            ]),
        ),
        ("__proto__".into(), Value::Map(vec![])),
        ("anonOptions".into(), options("account-1")),
    ]));
    let text = read_text(promptly(guest.worker.fetch(request)).await.unwrap()).await;
    assert_eq!(
        text,
        r#"{"method":"GET","own":["anonOptions","bytes","buffer","nested","__proto__"],"key":"account-1","bytes":[1,2],"isBytes":true,"buffer":[3],"nested":[true,true,null,true,[null,true,3]],"proto":true}"#
    );
}

#[tokio::test]
async fn refuses_a_forwarded_entry_named_like_a_request_member() {
    let guest = guest(&super::serving("() => 'served'"));
    let mut request = get("http://a.invalid/");
    request.extensions_mut().insert(RequestFields(vec![(
        "method".into(),
        Value::String("PUT".into()),
    )]));
    let error = promptly(guest.worker.fetch(request)).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);
    assert_eq!(ask(&guest.worker, "http://a.invalid/").await, "served");
}

#[tokio::test]
async fn a_pool_group_passes_forwarded_entries_to_its_worker() {
    let storage = tempfile::tempdir().unwrap();
    let dir = storage.path().to_owned();
    let source = super::serving("(call) => call.requestInit.anonOptions.isolationKey");
    let pool = WorkerPool::new(
        move || {
            AnonRpcWorker::from_bundle(
                source.as_bytes().to_vec(),
                BundleInit {
                    storage_dir: dir.clone(),
                    ..BundleInit::default()
                },
            )
        },
        WorkerPoolOptions::new(1),
    )
    .unwrap();
    let mut request = get("http://a.invalid/");
    request.extensions_mut().insert(RequestFields(vec![(
        "anonOptions".into(),
        Value::Map(vec![(
            "isolationKey".into(),
            Value::String("account-1".into()),
        )]),
    )]));
    let group = pool.group("a").unwrap();
    let text = read_text(promptly(group.fetch(request)).await.unwrap()).await;
    assert_eq!(text, "account-1");
}

const RESPONSE_HEAD: &str = include_str!("../fixtures/response-head.json");

/// The shared cases of §9.2 response heads, which the browser harness runs
/// too.
#[tokio::test]
async fn response_heads_match_the_shared_cases() {
    let fixture: serde_json::Value = serde_json::from_str(RESPONSE_HEAD).unwrap();
    let cases = fixture["cases"].as_array().unwrap();
    assert!(!cases.is_empty());
    println!("response-head.json: {} cases", cases.len());
    let guest = guest(
        r#"
(async () => {
  anonRpcWorker.signalReady();
  for (;;) {
    const call = await anonRpcWorker.acceptCall();
    call.respond({ status: Number(call.url.split("/").pop()), headers: [], body: "x" });
  }
})();
"#,
    );
    let worker = &guest.worker;
    promptly(worker.ready()).await.unwrap();
    for case in cases {
        let status = &case["status"];
        let response = promptly(worker.fetch(get(&format!("http://x.invalid/{status}")))).await;
        if case["refused"] == true {
            let error = response
                .err()
                .unwrap_or_else(|| panic!("{status} was accepted"));
            assert_eq!(error.code(), ErrorCode::ProtocolError, "{status}");
            continue;
        }
        let response = response.unwrap();
        let status = response.status().as_u16();
        assert_eq!(Some(u64::from(status)), case["status"].as_u64());
        let null_body = case["nullBody"] == true;
        let body = read_text(response).await;
        assert_eq!(body.is_empty(), null_body, "{status}: {body:?}");
        let listed = anon_rpc_catalog::wire::NULL_BODY_STATUSES.contains(&status);
        assert_eq!(listed, null_body, "{status}");
    }
}

const ERROR_DETAILS: &str = include_str!("../fixtures/error-details.json");

/// A plain value in harness-core's WirePlain form, as the fixture writes it.
fn wire_plain(json: &serde_json::Value) -> Value {
    use serde_json::Value as Json;
    let Json::Array(tagged) = json else {
        return match json {
            Json::Null => Value::Null,
            Json::Bool(b) => Value::Bool(*b),
            Json::Number(n) => Value::Number(n.as_f64().unwrap()),
            Json::String(s) => Value::String(s.clone()),
            _ => panic!("untagged object {json}"),
        };
    };
    let text = |i: usize| tagged[i].as_str().unwrap();
    match text(0) {
        "u" => Value::Undefined,
        "n" if text(1) == "-0" => Value::Number(-0.0),
        "n" => Value::Number(text(1).parse().unwrap()),
        "b" => Value::Bytes(
            (0..text(1).len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&text(1)[i..i + 2], 16).unwrap())
                .collect(),
        ),
        "a" => Value::Array(tagged[1..].iter().map(wire_plain).collect()),
        "o" => Value::Map(
            tagged[1..]
                .chunks(2)
                .map(|pair| (pair[0].as_str().unwrap().to_owned(), wire_plain(&pair[1])))
                .collect(),
        ),
        tag => panic!("unknown tag {tag}"),
    }
}

/// The shared cases of §8 error details, which harness-core runs too.
#[tokio::test]
async fn error_details_match_the_shared_cases() {
    let fixture: serde_json::Value = serde_json::from_str(ERROR_DETAILS).unwrap();
    let cases = fixture["cases"].as_array().unwrap();
    assert!(!cases.is_empty());
    println!("error-details.json: {} cases", cases.len());
    let errors: Vec<String> = cases
        .iter()
        .map(|case| format!("() => ({})", case["error"].as_str().unwrap()))
        .collect();
    let guest = guest(&format!(
        r#"
const CASES = [{}];
(async () => {{
  anonRpcWorker.signalReady();
  for (;;) {{
    const call = await anonRpcWorker.acceptCall();
    call.respond(Promise.reject(CASES[Number(call.url.split("/").pop())]()));
  }}
}})();
"#,
        errors.join(",\n")
    ));
    let worker = &guest.worker;
    promptly(worker.ready()).await.unwrap();
    for (i, case) in cases.iter().enumerate() {
        let name = case["name"].as_str().unwrap();
        let error = promptly(worker.fetch(get(&format!("http://x.invalid/{i}"))))
            .await
            .unwrap_err();
        let expected = match &case["details"] {
            serde_json::Value::Null => Vec::new(),
            details => match wire_plain(details) {
                Value::Map(entries) => entries,
                other => panic!("{name}: details are {other:?}"),
            },
        };
        assert_eq!(error.details(), expected, "{name}");
    }
}
