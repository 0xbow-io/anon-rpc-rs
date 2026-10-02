//! Embedded workers over local servers: bundles run in the sandbox, with
//! private networks allowed unless a test says otherwise.

use std::{
    convert::Infallible,
    sync::{Arc, Mutex},
    time::Duration,
};

use bytes::Bytes;
use http::{Request, StatusCode};
use http_body_util::BodyExt as _;
use tempfile::TempDir;
use tokio::sync::{mpsc, oneshot};

use super::{
    get,
    kps::{echo, kps_server},
    read_text, serve,
    specifier::{Chain, worker as specifier_worker},
    streaming, text,
};
use crate::{AnonRpcWorker, Body, BundleInit, ErrorCode, LogArg, LogLevel, Value};

pub(super) const PASSTHROUGH: &str = include_str!("fixtures/passthrough-worker.js");
pub(super) const TEST_WORKER: &str = include_str!("fixtures/test-worker.js");
pub(super) const STREAMING: &str = include_str!("fixtures/streaming-worker.js");
const HEADER_ECHO: &str = include_str!("fixtures/header-echo-worker.js");
const HEADER_CASES: &str = include_str!("fixtures/header-cases.json");

/// An embedded worker and the storage directory it lives in.
pub(super) struct Guest {
    pub(super) worker: AnonRpcWorker,
    pub(super) storage: TempDir,
}

pub(super) fn guest(source: &str) -> Guest {
    guest_with(source, |_| {})
}

pub(super) fn guest_with(source: &str, configure: impl FnOnce(&mut BundleInit)) -> Guest {
    let storage = tempfile::tempdir().unwrap();
    let mut init = BundleInit {
        storage_dir: storage.path().to_owned(),
        allow_private_networks: true,
        ..BundleInit::default()
    };
    configure(&mut init);
    Guest {
        worker: AnonRpcWorker::from_bundle(source.as_bytes().to_vec(), init),
        storage,
    }
}

/// Bound a step that must not hang.
pub(super) async fn promptly<T>(step: impl std::future::Future<Output = T>) -> T {
    tokio::time::timeout(Duration::from_secs(10), step)
        .await
        .expect("step timed out")
}

#[tokio::test]
async fn the_passthrough_bundle_answers_through_fetch() {
    let server = serve(|request: Request<hyper::body::Incoming>| async move {
        let body = request.into_body().collect().await.unwrap().to_bytes();
        text(
            StatusCode::OK,
            format!("echo {}", String::from_utf8_lossy(&body)),
        )
    })
    .await;
    let guest = guest(PASSTHROUGH);
    promptly(guest.worker.ready()).await.unwrap();

    let request = Request::post(server.url("/rpc"))
        .body(Body::from("eth_blockNumber"))
        .unwrap();
    let response = promptly(guest.worker.fetch(request)).await.unwrap();
    assert_eq!(response.status(), StatusCode::OK);
    assert_eq!(read_text(response).await, "echo eth_blockNumber");

    let response = promptly(guest.worker.fetch(get(&server.url("/"))))
        .await
        .unwrap();
    assert_eq!(read_text(response).await, "echo ");
    guest.worker.close();
    let error = guest.worker.fetch(get(&server.url("/"))).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
}

/// A guest that serves each call with `handler`, an async JavaScript
/// function of the call that returns the response's text.
fn serving(handler: &str) -> String {
    format!(
        r#"
const handle = {handler};
(async () => {{
  anonRpcWorker.signalReady();
  for (;;) {{
    const call = await anonRpcWorker.acceptCall();
    call.respond(Promise.resolve(handle(call)).then((text) => ({{
      status: 200, headers: [], body: new TextEncoder().encode(String(text)),
    }})));
  }}
}})();
"#
    )
}

async fn ask(worker: &AnonRpcWorker, url: &str) -> String {
    read_text(promptly(worker.fetch(get(url))).await.unwrap()).await
}

/// The next log entry's first argument, as text.
async fn next_log(worker: &AnonRpcWorker) -> String {
    match promptly(worker.accept_log()).await.unwrap().args.remove(0) {
        LogArg::String(text) => text,
        other => panic!("unexpected log argument {other:?}"),
    }
}

fn stream_of(mut chunks: mpsc::Receiver<Bytes>) -> Body {
    Body::from_stream(futures_util::stream::poll_fn(move |cx| {
        chunks
            .poll_recv(cx)
            .map(|chunk| chunk.map(Ok::<_, Infallible>))
    }))
}

#[tokio::test]
async fn streams_a_response_body_before_the_server_ends_it() {
    let (chunks, receiver) = mpsc::channel(1);
    let receiver = Arc::new(Mutex::new(Some(receiver)));
    let server = serve(move |_: Request<hyper::body::Incoming>| {
        let receiver = receiver.lock().unwrap().take().unwrap();
        async move { streaming(receiver) }
    })
    .await;
    let guest = guest(STREAMING);
    chunks.send(Bytes::from_static(b"first")).await.unwrap();

    let response = promptly(guest.worker.fetch(get(&server.url("/"))))
        .await
        .unwrap();
    let mut body = response.into_body();
    let first = promptly(body.frame()).await.unwrap().unwrap();
    assert_eq!(first.into_data().unwrap(), "first");
    chunks.send(Bytes::from_static(b"second")).await.unwrap();
    drop(chunks);
    assert_eq!(promptly(body.collect()).await.unwrap().to_bytes(), "second");
}

#[tokio::test]
async fn streams_an_upload_to_the_server_before_its_producer_finishes() {
    let (seen, first) = oneshot::channel::<Bytes>();
    let seen = Arc::new(Mutex::new(Some(seen)));
    let server = serve(move |request: Request<hyper::body::Incoming>| {
        let seen = seen.lock().unwrap().take();
        async move {
            let mut body = request.into_body();
            let first = body.frame().await.unwrap().unwrap().into_data().unwrap();
            seen.unwrap().send(first.clone()).unwrap();
            let rest = body.collect().await.unwrap().to_bytes();
            text(StatusCode::OK, [first, rest].concat())
        }
    })
    .await;
    let guest = guest(STREAMING);
    let (producer, chunks) = mpsc::channel(1);
    let request = Request::post(server.url("/upload"))
        .body(stream_of(chunks))
        .unwrap();
    let worker = guest.worker.clone();
    let response = tokio::spawn(async move { worker.fetch(request).await });

    producer.send(Bytes::from_static(b"first")).await.unwrap();
    assert_eq!(promptly(first).await.unwrap(), "first");
    producer.send(Bytes::from_static(b" second")).await.unwrap();
    drop(producer);
    let response = promptly(response).await.unwrap().unwrap();
    assert_eq!(read_text(response).await, "first second");
}

/// Rewrites a call to `http://kps-echo.invalid/` into test-worker's
/// `kps+echo://<x-kps-addr>`, a URL `http::Uri` cannot hold, since a KPS
/// address carries two colons.
const KPS_ECHO_URL: &str = r#"
const acceptCall = anonRpcWorker.acceptCall.bind(anonRpcWorker);
anonRpcWorker.acceptCall = async (opts) => {
  const call = await acceptCall(opts);
  const addr = call.requestInit.headers.find(([k]) => k === "x-kps-addr")?.[1];
  return addr ? Object.assign(Object.create(call), { url: `kps+echo://${addr}` }) : call;
};
"#;

#[tokio::test]
async fn round_trips_kps_echo_through_the_test_worker() {
    let echo = kps_server(echo);
    let guest = guest(&format!("{KPS_ECHO_URL}\n{TEST_WORKER}"));
    for (via, count) in [("open", "1"), ("dial", "2")] {
        let request = Request::post("http://kps-echo.invalid/")
            .header("x-kps-addr", &echo.addr)
            .header("x-kps-via", via)
            .body(Body::from("ping over kps"))
            .unwrap();
        let response = promptly(guest.worker.fetch(request)).await.unwrap();
        assert_eq!(response.status(), StatusCode::OK);
        assert_eq!(response.headers()["x-anon-rpc-call-count"], count);
        assert_eq!(
            response.headers().contains_key("x-kps-remote"),
            via == "dial"
        );
        assert_eq!(read_text(response).await, "ping over kps");
    }
}

#[tokio::test]
async fn the_address_constructor_serves_the_passthrough_bundle() {
    let server = serve(|request: Request<hyper::body::Incoming>| async move {
        match request.uri().path() {
            "/bundle.js" => text(StatusCode::OK, PASSTHROUGH),
            _ => text(StatusCode::OK, "0x1312d00"),
        }
    })
    .await;
    let worker = specifier_worker(Chain {
        hash: crate::specifier::keccak256(PASSTHROUGH.as_bytes()),
        resolvers: vec![server.url("/bundle.js")],
    });
    promptly(worker.ready()).await.unwrap();
    assert_eq!(ask(&worker, &server.url("/rpc")).await, "0x1312d00");
}

const STORAGE: &str = r#"(() => {
const { storage } = anonRpcWorker;
const text = (bytes) => new TextDecoder().decode(bytes);
async function handle(call) {
  const url = new URL(call.url);
  const key = url.searchParams.get("key");
  const prefix = url.searchParams.get("prefix") ?? undefined;
  switch (url.pathname) {
    case "/set": return storage.set(key, new TextEncoder().encode(url.searchParams.get("value"))).then(() => "ok");
    case "/get": { const value = await storage.get(key); return value === undefined ? "undefined" : text(value); }
    case "/has": return String(await storage.has(key));
    case "/delete": return storage.delete(key).then(() => "ok");
    case "/list": { const keys = []; for await (const k of storage.list({ prefix })) keys.push(k); return keys.join(","); }
    case "/clear": return storage.clear({ prefix }).then(() => "ok");
  }
}
return handle;
})()"#;

#[tokio::test]
async fn storage_persists_per_namespace_and_honours_prefixes() {
    let first = guest(&serving(STORAGE));
    let dir = first.storage.path().to_owned();
    let worker = &first.worker;
    assert_eq!(
        ask(worker, "http://s.invalid/get?key=absent").await,
        "undefined"
    );
    for key in ["a", "p/1", "p/2", "q/1"] {
        assert_eq!(
            ask(
                worker,
                &format!("http://s.invalid/set?key={key}&value=v{key}")
            )
            .await,
            "ok"
        );
    }
    assert_eq!(
        ask(worker, "http://s.invalid/list?prefix=p/").await,
        "p/1,p/2"
    );
    assert_eq!(ask(worker, "http://s.invalid/has?key=q/1").await, "true");
    worker.close();

    let reopened = guest_with(&serving(STORAGE), |init| init.storage_dir = dir.clone());
    let worker = &reopened.worker;
    assert_eq!(ask(worker, "http://s.invalid/get?key=a").await, "va");
    assert_eq!(ask(worker, "http://s.invalid/clear?prefix=p/").await, "ok");
    assert_eq!(ask(worker, "http://s.invalid/list").await, "a,q/1");
    assert_eq!(ask(worker, "http://s.invalid/delete?key=a").await, "ok");
    assert_eq!(ask(worker, "http://s.invalid/has?key=a").await, "false");

    let other = format!("{}\n// another bundle, another namespace", serving(STORAGE));
    let other = guest_with(&other, |init| init.storage_dir = dir.clone());
    assert_eq!(
        ask(&other.worker, "http://s.invalid/get?key=q/1").await,
        "undefined"
    );
    assert_eq!(ask(&other.worker, "http://s.invalid/list").await, "");
    assert_eq!(ask(worker, "http://s.invalid/get?key=q/1").await, "vq/1");
}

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
      call.respond(Promise.reject(Object.assign(new Error("chain not served"), { code: "unsupported-chain" })));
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
async fn signal_failed_is_terminal_before_and_after_readiness() {
    let before = guest(
        r#"
(async () => {
  await anonRpcWorker.acceptCall();
  anonRpcWorker.signalFailed({ code: "unsupported-chain", message: "chain 7 is not served" });
  anonRpcWorker.signalFailed({ code: "other" });
  anonRpcWorker.signalReady();
})();
"#,
    );
    let pending = promptly(before.worker.fetch(get("http://x.invalid/")))
        .await
        .unwrap_err();
    assert_eq!(pending.worker_code(), Some("unsupported-chain"));
    let ready = promptly(before.worker.ready()).await.unwrap_err();
    assert_eq!(ready.worker_code(), Some("unsupported-chain"));
    assert_eq!(ready.to_string(), "chain 7 is not served");
    let later = promptly(before.worker.fetch(get("http://x.invalid/")))
        .await
        .unwrap_err();
    assert_eq!(later.worker_code(), Some("unsupported-chain"));

    let after = guest(
        r#"
(async () => {
  anonRpcWorker.signalReady();
  await anonRpcWorker.acceptCall();
  anonRpcWorker.signalFailed({ code: "unsupported-chain" });
})();
"#,
    );
    promptly(after.worker.ready()).await.unwrap();
    let pending = promptly(after.worker.fetch(get("http://x.invalid/")))
        .await
        .unwrap_err();
    assert_eq!(pending.worker_code(), Some("unsupported-chain"));
    assert_eq!(pending.code(), ErrorCode::InternalError);
    let later = promptly(after.worker.fetch(get("http://x.invalid/")))
        .await
        .unwrap_err();
    assert_eq!(later.worker_code(), Some("unsupported-chain"));
}

#[tokio::test]
async fn a_hostile_guest_fails_only_its_own_worker() {
    let server =
        serve(|_: Request<hyper::body::Incoming>| async { text(StatusCode::OK, "alive") }).await;
    let healthy = guest(PASSTHROUGH);
    let hostile = [
        ("throw new Error('boom');", ErrorCode::InternalError, "boom"),
        ("for (;;) {}", ErrorCode::Timeout, "without yielding"),
        (
            "(function f() { return f(); })();",
            ErrorCode::InternalError,
            "RangeError",
        ),
        (
            "const a = []; for (;;) a.push(new Uint8Array(1 << 20));",
            ErrorCode::InternalError,
            "out of memory",
        ),
    ]
    .map(|(source, code, reason)| {
        (
            guest(&format!("anonRpcWorker.signalReady();\n{source}")),
            code,
            reason,
        )
    });
    for (guest, code, reason) in &hostile {
        let error = tokio::time::timeout(Duration::from_secs(15), async {
            match guest.worker.ready().await {
                Err(error) => error,
                Ok(()) => guest
                    .worker
                    .fetch(get("http://x.invalid/"))
                    .await
                    .unwrap_err(),
            }
        })
        .await
        .expect("a hostile guest was not stopped");
        assert_eq!(error.code(), *code, "{error}");
        assert!(error.to_string().contains(reason), "{error}");
    }
    assert_eq!(ask(&healthy.worker, &server.url("/")).await, "alive");
}

#[tokio::test]
async fn guest_fetch_refuses_private_networks_unless_allowed() {
    let server =
        serve(|_: Request<hyper::body::Incoming>| async { text(StatusCode::OK, "reached") }).await;
    let probe = serving(&format!(
        r#"async () => {{
  const out = [];
  for (const url of [{loopback:?}, {localhost:?}]) {{
    try {{ out.push(await (await fetch(url)).text()); }} catch (e) {{ out.push(e.code); }}
  }}
  return out.join(",");
}}"#,
        loopback = server.url("/").replace("localhost", "127.0.0.1"),
        localhost = server.url("/"),
    ));
    let refused = guest_with(&probe, |init| init.allow_private_networks = false);
    assert_eq!(
        ask(&refused.worker, "http://x.invalid/").await,
        "permission-denied,permission-denied"
    );
    let allowed = guest(&probe);
    assert_eq!(
        ask(&allowed.worker, "http://x.invalid/").await,
        "reached,reached"
    );
}

#[tokio::test]
async fn delivers_config_values_intact() {
    let probe = serving(
        r#"() => JSON.stringify({
  type: typeof anonRpcWorker.config,
  bytes: anonRpcWorker.config && anonRpcWorker.config.bytes instanceof Uint8Array
    ? [...anonRpcWorker.config.bytes] : null,
  keys: anonRpcWorker.config ? Object.keys(anonRpcWorker.config) : null,
  plain: anonRpcWorker.config ? Object.getPrototypeOf(anonRpcWorker.config) === Object.prototype : null,
  config: anonRpcWorker.config,
})"#,
    );
    let config = Value::Map(vec![
        ("bytes".into(), Value::Bytes(vec![1, 2, 255])),
        (
            "list".into(),
            Value::Array(vec![
                Value::Number(1.5),
                Value::String("two".into()),
                Value::Null,
                Value::Bool(true),
            ]),
        ),
        (
            "nested".into(),
            Value::Map(vec![("$bytes".into(), Value::String("AQI=".into()))]),
        ),
        (
            "__proto__".into(),
            Value::Map(vec![("inherited".into(), Value::Bool(true))]),
        ),
    ]);
    let configured = guest_with(&probe, |init| init.config = Some(config));
    let report: serde_json::Value =
        serde_json::from_str(&ask(&configured.worker, "http://x.invalid/").await).unwrap();
    assert_eq!(report["type"], "object");
    assert_eq!(report["bytes"], serde_json::json!([1, 2, 255]));
    assert_eq!(
        report["config"]["list"],
        serde_json::json!([1.5, "two", null, true])
    );
    assert_eq!(
        report["config"]["nested"],
        serde_json::json!({"$bytes": "AQI="})
    );
    // Each entry is an own property, as structured clone makes it, so a
    // `__proto__` key never reaches the prototype setter.
    assert_eq!(
        report["keys"],
        serde_json::json!(["bytes", "list", "nested", "__proto__"])
    );
    assert_eq!(report["plain"], true);
    assert_eq!(
        report["config"]["__proto__"],
        serde_json::json!({"inherited": true})
    );

    let bare = guest(&probe);
    let report: serde_json::Value =
        serde_json::from_str(&ask(&bare.worker, "http://x.invalid/").await).unwrap();
    assert_eq!(report["type"], "undefined");

    let infinite = guest_with(&probe, |init| {
        init.config = Some(Value::Number(f64::INFINITY))
    });
    let error = promptly(infinite.worker.ready()).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);
    assert!(error.to_string().contains("non-finite"), "{error}");
}

#[tokio::test]
async fn structured_clone_keeps_a_proto_key_as_its_own() {
    let guest = guest(&serving(
        r#"() => {
  const copy = structuredClone(JSON.parse('{"__proto__": {"inherited": true}}'));
  return JSON.stringify([Object.keys(copy), Object.getPrototypeOf(copy) === Object.prototype]);
}"#,
    ));
    assert_eq!(
        ask(&guest.worker, "http://x.invalid/").await,
        r#"[["__proto__"],true]"#
    );
}

#[tokio::test]
async fn logs_carry_every_log_arg() {
    let guest = guest(
        r#"
anonRpcWorker.log.warn("text", 1.5, true, null, undefined, new Uint8Array([1, 2]), [1, "a"], { k: "v", n: { d: 2 } }, NaN);
anonRpcWorker.signalReady();
"#,
    );
    let entry = promptly(guest.worker.accept_log()).await.unwrap();
    assert_eq!(entry.level, LogLevel::Warn);
    let (last, args) = entry.args.split_last().unwrap();
    assert!(matches!(last, LogArg::Number(n) if n.is_nan()));
    assert_eq!(
        args,
        [
            LogArg::String("text".into()),
            LogArg::Number(1.5),
            LogArg::Bool(true),
            LogArg::Null,
            LogArg::Undefined,
            LogArg::Bytes(vec![1, 2]),
            LogArg::Array(vec![LogArg::Number(1.0), LogArg::String("a".into())]),
            LogArg::Object(vec![
                ("k".into(), LogArg::String("v".into())),
                (
                    "n".into(),
                    LogArg::Object(vec![("d".into(), LogArg::Number(2.0))])
                ),
            ]),
        ]
    );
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
