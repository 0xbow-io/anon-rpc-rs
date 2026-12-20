#![cfg_attr(
    feature = "tor",
    expect(
        clippy::disallowed_methods,
        reason = "the live checks time real bootstraps"
    )
)]

#[cfg(feature = "tor")]
use std::time::{Duration, Instant};

#[cfg(feature = "tor")]
use anon_rpc::AnonRpcWorker;
use anon_rpc::HttpRpcProvider;
#[cfg(feature = "tor")]
use anon_rpc::{ErrorCode, Request, RequestFields, TorConfig, Value};
#[cfg(feature = "tor")]
use tempfile::TempDir;

#[cfg(feature = "tor")]
const BOOTSTRAP_LIMIT: Duration = Duration::from_secs(300);
const MAINNET: &str = "https://ethereum-rpc.publicnode.com";
const PASSTHROUGH: &str = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";
#[cfg(feature = "tor")]
const ONION: &str = "http://2gzyxa5ihm7nsggfxnu52rck2vv4rvmdlkiu3zzui5du4xyclen53wid.onion/";

#[cfg(feature = "tor")]
fn config(dir: &TempDir) -> TorConfig {
    TorConfig {
        state_dir: dir.path().join("state"),
        cache_dir: dir.path().join("cache"),
    }
}
#[cfg(feature = "tor")]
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
#[cfg(feature = "tor")]
async fn get(worker: &AnonRpcWorker, url: &str) -> (u16, String) {
    let mut attempt = 1;
    let response = loop {
        let mut request = Request::get(url);
        if attempt > 1 {
            let key = Value::String(format!("attempt-{attempt}"));
            request = request.with_fields(RequestFields(vec![(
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
    let body = response.into_body().bytes().await.unwrap();
    (status, String::from_utf8_lossy(&body).into_owned())
}

#[cfg(feature = "tor")]
async fn assert_is_tor(worker: &AnonRpcWorker) {
    let (status, body) = get(worker, "https://check.torproject.org/api/ip").await;
    assert_eq!(status, 200);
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
    assert_eq!(status, 200);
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
#[ignore = "uses mainnet"]
async fn reads_the_passthrough_specifier_on_mainnet() {
    let provider = HttpRpcProvider::new(MAINNET);
    anon_rpc::specifier::check_chain(&provider, 1)
        .await
        .unwrap();
    let pinned = anon_rpc::specifier::read(&provider, &PASSTHROUGH.parse().unwrap())
        .await
        .unwrap();
    assert_ne!(pinned.resolvers.len(), 0);
}
