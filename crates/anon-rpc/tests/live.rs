//! Checks against the live Tor network, mainnet, and Sepolia. Run with
//! `cargo test -p anon-rpc --locked -- --ignored --nocapture`.

#[cfg(feature = "tor")]
use std::time::Instant;
use std::{sync::Arc, time::Duration};

use anon_rpc::{AnonRpcWorker, Body, HttpRpcProvider, WorkerInit};
#[cfg(feature = "tor")]
use anon_rpc::{ErrorCode, RequestFields, TorConfig, Value};
use http::{Request, StatusCode};
use http_body_util::BodyExt as _;
#[cfg(feature = "tor")]
use tempfile::TempDir;

const BOOTSTRAP_LIMIT: Duration = Duration::from_secs(300);
const MAINNET: &str = "https://ethereum-rpc.publicnode.com";
const SEPOLIA: &str = "https://ethereum-sepolia-rpc.publicnode.com";
const PASSTHROUGH: &str = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";
const NYM: &str = "0x3aCD9742C68F6d993066Ae25533e09b9e1f60eD0";
// On Sepolia, unlike the others.
const NOX: &str = "0x35133267A8F7EC35046a83DCA0f4Ca8A6e1b7A9A";
#[cfg(feature = "tor")]
const ONION: &str = "http://2gzyxa5ihm7nsggfxnu52rck2vv4rvmdlkiu3zzui5du4xyclen53wid.onion/";

#[cfg(feature = "tor")]
fn config(dir: &TempDir) -> TorConfig {
    TorConfig {
        state_dir: dir.path().join("state"),
        cache_dir: dir.path().join("cache"),
    }
}

/// Wait for `worker` to be ready, or fail with the tail of its log.
async fn ready(worker: &AnonRpcWorker) {
    let outcome = tokio::time::timeout(BOOTSTRAP_LIMIT, worker.ready()).await;
    if let Ok(Ok(())) = outcome {
        return;
    }
    worker.close();
    let mut tail = Vec::new();
    while let Ok(entry) = worker.accept_log().await {
        tail.push(format!("{:?} {:?}", entry.level, entry.args));
    }
    panic!("bootstrap failed: {outcome:?}\n{}", tail.join("\n"));
}

/// GET `url`. After a network failure, such as an exit ending the stream,
/// it tries again under a new isolation key, on a new circuit, as a host
/// does: up to three attempts.
#[cfg(feature = "tor")]
async fn get(worker: &AnonRpcWorker, url: &str) -> (StatusCode, String) {
    let mut attempt = 1;
    let response = loop {
        let mut request = Request::get(url).body(Body::empty()).unwrap();
        if attempt > 1 {
            let key = Value::String(format!("attempt-{attempt}"));
            request.extensions_mut().insert(RequestFields(vec![(
                "anonOptions".into(),
                Value::Map(vec![("isolationKey".into(), key)]),
            )]));
        }
        match worker.fetch(request).await {
            Err(error) if attempt < 3 && error.code() == ErrorCode::NetworkError => {
                eprintln!("attempt {attempt}: {error}");
                attempt += 1;
            }
            result => break result.unwrap(),
        }
    };
    let status = response.status();
    let body = response.into_body().collect().await.unwrap().to_bytes();
    (status, String::from_utf8_lossy(&body).into_owned())
}

#[cfg(feature = "tor")]
async fn assert_is_tor(worker: &AnonRpcWorker) {
    let (status, body) = get(worker, "https://check.torproject.org/api/ip").await;
    assert_eq!(status, StatusCode::OK);
    assert!(body.contains("\"IsTor\":true"), "{body}");
}

#[cfg(feature = "tor")]
#[tokio::test(flavor = "multi_thread")]
#[ignore = "uses the live Tor network"]
async fn fetches_over_tor() {
    let dir = tempfile::tempdir().unwrap();
    let worker = AnonRpcWorker::tor(config(&dir));
    ready(&worker).await;
    assert_is_tor(&worker).await;
    worker.close();
}

#[cfg(feature = "tor")]
#[tokio::test(flavor = "multi_thread")]
#[ignore = "uses the live Tor network"]
async fn two_workers_fetch_independently() {
    let dir = tempfile::tempdir().unwrap();
    let first = AnonRpcWorker::tor(config(&dir));
    let second = AnonRpcWorker::tor(config(&dir));
    ready(&first).await;
    ready(&second).await;
    assert_is_tor(&first).await;
    assert_is_tor(&second).await;

    first.close();
    assert_is_tor(&second).await;
    second.close();
}

#[cfg(feature = "tor")]
#[tokio::test(flavor = "multi_thread")]
#[ignore = "uses the live Tor network"]
async fn fetches_an_onion_service() {
    let dir = tempfile::tempdir().unwrap();
    let worker = AnonRpcWorker::tor(config(&dir));
    ready(&worker).await;
    let (status, _) = get(&worker, ONION).await;
    assert_eq!(status, StatusCode::OK);
    worker.close();
}

#[cfg(feature = "tor")]
#[tokio::test(flavor = "multi_thread")]
#[ignore = "uses the live Tor network"]
async fn restarts_on_the_same_directories() {
    let dir = tempfile::tempdir().unwrap();

    let started = Instant::now();
    let first = AnonRpcWorker::tor(config(&dir));
    ready(&first).await;
    let cold = started.elapsed();
    drop(first);

    let started = Instant::now();
    let second = AnonRpcWorker::tor(config(&dir));
    ready(&second).await;
    let warm = started.elapsed();
    assert_is_tor(&second).await;
    second.close();

    eprintln!("bootstrap: cold {cold:.1?}, warm {warm:.1?}");
}

#[tokio::test(flavor = "multi_thread")]
#[ignore = "uses mainnet and the passthrough worker's resolvers"]
async fn the_passthrough_specifier_serves_by_address() {
    let dir = tempfile::tempdir().unwrap();
    let mut init = WorkerInit::new(
        PASSTHROUGH.parse().unwrap(),
        Arc::new(HttpRpcProvider::new(MAINNET)),
    );
    init.storage_dir = dir.path().to_owned();
    let worker = AnonRpcWorker::new(init);
    ready(&worker).await;
    let request = Request::post(MAINNET)
        .header("content-type", "application/json")
        .body(Body::from(
            r#"{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}"#,
        ))
        .unwrap();
    let response = worker.fetch(request).await.unwrap();
    assert_eq!(response.status(), StatusCode::OK);
    let body = response.into_body().collect().await.unwrap().to_bytes();
    assert!(String::from_utf8_lossy(&body).contains(r#""result":"0x1""#));
    worker.close();
}

/// The Nym and Nox bundles need what the sandbox does not provide: Nym spawns
/// a nested `Worker`, and Nox instantiates `WebAssembly`. Each passes the
/// chain check, verifies against its specifier, and then fails at its first
/// instruction. Failing `ready` is the supported outcome; a bundle that starts
/// here needs these docs updated.
#[tokio::test(flavor = "multi_thread")]
#[ignore = "uses mainnet, Sepolia, and the Nym and Nox resolvers"]
async fn the_mixnet_workers_fail_closed_in_the_sandbox() {
    for (name, address, rpc, chain_id) in
        [("nym", NYM, MAINNET, 1), ("nox", NOX, SEPOLIA, 11_155_111)]
    {
        let dir = tempfile::tempdir().unwrap();
        let mut init = WorkerInit::new(
            address.parse().unwrap(),
            Arc::new(HttpRpcProvider::new(rpc)),
        );
        init.specifier_chain_id = Some(chain_id);
        init.storage_dir = dir.path().to_owned();
        let worker = AnonRpcWorker::new(init);
        let outcome = tokio::time::timeout(Duration::from_secs(120), worker.ready())
            .await
            .unwrap_or_else(|_| panic!("{name}: ready did not settle"));
        let error = outcome.expect_err(name);
        eprintln!("{name}: {error}");
        // Failed by the bundle running, not by the chain check, the specifier
        // read, or a resolver: those fail before any worker code runs.
        assert!(
            error.to_string().starts_with("worker error: "),
            "{name}: {error}"
        );
        let request = Request::post(MAINNET).body(Body::from("{}")).unwrap();
        assert!(
            worker.fetch(request).await.is_err(),
            "{name}: a failed worker serves nothing"
        );
        worker.close();
    }
}
