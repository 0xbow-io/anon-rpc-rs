//! Embedded workers over local servers: bundles run in the sandbox, with
//! private networks allowed unless a test says otherwise.

mod bridge;
mod calls;
mod fetch;
mod kps;
mod storage;

use std::time::Duration;

use http::{Request, StatusCode};
use http_body_util::BodyExt as _;
use tempfile::TempDir;

use super::{
    get, read_text, serve,
    specifier::{Chain, worker as specifier_worker},
    text,
};
use crate::{AnonRpcWorker, Body, BundleInit, ErrorCode, LogArg};

pub(super) const PASSTHROUGH: &str = include_str!("../fixtures/passthrough-worker.js");
pub(super) const TEST_WORKER: &str = include_str!("../fixtures/test-worker.js");
pub(super) const STREAMING: &str = include_str!("../fixtures/streaming-worker.js");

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

/// Await `step`, failing the test after 10 seconds.
pub(super) async fn promptly<T>(step: impl std::future::Future<Output = T>) -> T {
    tokio::time::timeout(Duration::from_secs(10), step)
        .await
        .expect("step timed out")
}

/// A guest that serves each call with `handler`, an async JavaScript
/// function of the call that returns the response's text.
pub(super) fn serving(handler: &str) -> String {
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

pub(super) async fn ask(worker: &AnonRpcWorker, url: &str) -> String {
    read_text(promptly(worker.fetch(get(url))).await.unwrap()).await
}

/// The next log entry's first argument, as text.
pub(super) async fn next_log(worker: &AnonRpcWorker) -> String {
    match promptly(worker.accept_log()).await.unwrap().args.remove(0) {
        LogArg::String(text) => text,
        other => panic!("unexpected log argument {other:?}"),
    }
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
        (
            "setTimeout(() => { throw new Error('late'); });",
            ErrorCode::InternalError,
            "Error: late",
        ),
        (
            "queueMicrotask(() => { throw new TypeError('soon'); });",
            ErrorCode::InternalError,
            "TypeError: soon",
        ),
        (
            "const c = new AbortController(); c.signal.addEventListener('abort', () => { throw 'heard'; }); c.abort();",
            ErrorCode::InternalError,
            "worker error: heard",
        ),
        ("for (;;) {}", ErrorCode::Timeout, "without yielding"),
        (
            "(function f() { Promise.resolve().then(f); })();",
            ErrorCode::Timeout,
            "without yielding",
        ),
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
async fn closing_a_worker_ends_a_guest_that_keeps_queueing_jobs() {
    let guest = guest(
        "anonRpcWorker.signalReady();\nconsole.log('flooding');\n(function f() { Promise.resolve().then(f); })();",
    );
    promptly(guest.worker.ready()).await.unwrap();
    assert_eq!(next_log(&guest.worker).await, "flooding");
    let held = guest.worker.liveness();
    guest.worker.close();
    drop(guest.worker);
    // The guest's deadline is 5 seconds, so only the close can end it sooner.
    tokio::time::timeout(Duration::from_secs(2), async {
        while held() {
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
    })
    .await
    .expect("the guest outlived its worker");
}
