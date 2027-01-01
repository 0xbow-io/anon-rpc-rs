use std::time::Duration;

use anon_rpc::{AnonRpcWorker, ErrorCode, vectors::NetworkError};
use hyper::StatusCode;
use tokio::time::{sleep, timeout};

use super::{Fake, PROMPTLY, Server, get, info, read_text, serve, streaming, text, tor_error};

async fn server() -> Server {
    serve(|request: hyper::Request<_>| async move {
        match request.uri().path() {
            "/hang" => std::future::pending().await,
            "/stream" => {
                let (chunks, receiver) = tokio::sync::mpsc::channel(1);
                std::mem::forget(chunks);
                streaming(receiver)
            }
            _ => text(StatusCode::OK, "ok"),
        }
    })
    .await
}

#[tokio::test]
async fn fetch_before_ready_waits_for_it() {
    let server = server().await;
    let fake = Fake::gated();
    let worker = fake.worker();

    let fetch = tokio::spawn({
        let worker = worker.clone();
        let request = get(&server.url("/"));
        async move { worker.fetch(request).await }
    });
    sleep(Duration::from_millis(50)).await;
    assert!(!fetch.is_finished());
    assert_eq!(server.connections(), 0);

    fake.open(Ok(()));
    let response = timeout(PROMPTLY, fetch).await.unwrap().unwrap().unwrap();
    assert_eq!(read_text(response).await, "ok");
}

#[tokio::test]
async fn fetch_before_ready_fails_with_the_bootstrap_error() {
    let fake = Fake::gated();
    let worker = fake.worker();

    let fetch = tokio::spawn({
        let worker = worker.clone();
        async move { worker.fetch(get("http://localhost:1/")).await }
    });
    sleep(Duration::from_millis(50)).await;
    fake.open(Err(tor_error("bootstrap failed: timed out")));

    let error = timeout(PROMPTLY, fetch)
        .await
        .unwrap()
        .unwrap()
        .unwrap_err();
    let ready = worker.ready().await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::NetworkError);
    assert_eq!(error.to_string(), ready.to_string());
}

#[tokio::test]
async fn close_fails_in_flight_fetches_and_unread_bodies_at_once() {
    let server = server().await;
    let worker = Fake::ready().worker();
    let response = worker.fetch(get(&server.url("/stream"))).await.unwrap();
    let hanging = tokio::spawn({
        let worker = worker.clone();
        let request = get(&server.url("/hang"));
        async move { worker.fetch(request).await }
    });
    sleep(Duration::from_millis(50)).await;

    worker.close();

    let error = timeout(PROMPTLY, hanging)
        .await
        .unwrap()
        .unwrap()
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
    let mut body = response.into_body();
    let error = timeout(PROMPTLY, body.next_chunk())
        .await
        .unwrap()
        .unwrap()
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
}

#[tokio::test]
async fn close_is_idempotent() {
    let fake = Fake::gated();
    let worker = fake.worker();

    worker.close();
    worker.close();

    assert_eq!(worker.ready().await.unwrap_err().code(), ErrorCode::Closed);
    let error = worker.fetch(get("http://localhost:1/")).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
    assert_eq!(worker.accept_log().await.unwrap(), info("worker closed"));
    assert_eq!(
        worker.accept_log().await.unwrap_err().code(),
        ErrorCode::Closed
    );
}

#[tokio::test]
async fn logs_each_new_bootstrap_status_in_order_then_ready() {
    let fake = Fake::gated();
    let statuses = [
        "10%: connecting",
        "10%: connecting",
        "50%: loading",
        "90%: done",
    ];
    fake.report_then_open(
        statuses
            .iter()
            .map(|status| Ok((*status).to_owned()))
            .collect(),
    );
    let worker = fake.worker();

    for expected in [
        "Tor bootstrap: 10%: connecting",
        "Tor bootstrap: 50%: loading",
        "Tor bootstrap: 90%: done",
        "Tor is ready",
    ] {
        let entry = timeout(PROMPTLY, worker.accept_log()).await.unwrap();
        assert_eq!(entry.unwrap(), info(expected));
    }
}

#[tokio::test]
async fn a_bootstrap_status_error_fails_ready() {
    let fake = Fake::gated();
    fake.report(vec![Err(NetworkError {
        kind: Some("ClockSkew".into()),
        ..tor_error("Tor cannot bootstrap: clock skewed")
    })]);

    let error = fake.worker().ready().await.unwrap_err();

    assert_eq!(error.code(), ErrorCode::NetworkError);
    assert_eq!(super::tor_kind(&error), Some("ClockSkew"));
}

#[tokio::test]
async fn a_dropped_log_read_consumes_nothing() {
    let fake = Fake::gated();
    let worker = fake.worker();

    let pending = timeout(Duration::from_millis(20), worker.accept_log()).await;
    assert!(pending.is_err());
    fake.open(Ok(()));

    let entry = timeout(PROMPTLY, worker.accept_log()).await.unwrap();
    assert_eq!(entry.unwrap(), info("Tor is ready"));
}

#[tokio::test]
async fn keeps_the_newest_thousand_log_entries() {
    let fake = Fake::gated();
    fake.report_then_open((0..1005).map(|n| Ok(format!("{n}"))).collect());
    let worker = fake.worker();
    worker.ready().await.unwrap();

    worker.close();

    let mut seen = Vec::new();
    while let Ok(entry) = timeout(PROMPTLY, worker.accept_log()).await.unwrap() {
        seen.push(entry);
    }
    assert_eq!(seen.len(), 1000);
    assert_eq!(seen[0], info("Tor bootstrap: 7"));
    assert_eq!(seen[997], info("Tor bootstrap: 1004"));
    assert_eq!(seen[998], info("Tor is ready"));
    assert_eq!(seen[999], info("worker closed"));
}

#[cfg(feature = "tor")]
#[tokio::test]
async fn a_clock_skew_the_tor_client_reports_fails_ready() {
    use anon_rpc::vectors::tor_error;
    use anon_rpc_tor_native::Failure;

    let blockage = "the relay's certificates expired 3 hours ago by this clock";
    let fake = Fake::gated();
    fake.report(vec![Err(tor_error(&Failure::Tor {
        kind: anon_rpc_tor::kind::Kind::ClockSkew,
        detail: blockage.into(),
    }))]);

    let error = fake.worker().ready().await.unwrap_err();

    assert_eq!(error.code(), ErrorCode::NetworkError);
    assert_eq!(
        error.details(),
        [(
            "torKind".into(),
            anon_rpc::Value::String("ClockSkew".into())
        )]
    );
    assert!(error.to_string().contains(blockage));
}

#[cfg(feature = "tor")]
#[tokio::test]
async fn a_worker_on_an_unresolved_default_fails_with_unsupported_and_creates_nothing() {
    let entries = || {
        let mut names: Vec<_> = std::fs::read_dir(".")
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .collect();
        names.sort();
        names
    };
    let before = entries();

    let tor = AnonRpcWorker::tor(anon_rpc::TorConfig {
        state_dir: std::path::PathBuf::new(),
        cache_dir: std::path::PathBuf::new(),
    });

    assert_eq!(
        tor.ready().await.unwrap_err().code(),
        ErrorCode::Unsupported
    );
    assert_eq!(entries(), before);
}

#[tokio::test]
async fn an_obsolete_client_fails_its_worker_and_every_later_call() {
    let server = server().await;
    let fake = Fake::ready();
    let worker = fake.worker();
    worker.ready().await.unwrap();
    let pending = tokio::spawn({
        let worker = worker.clone();
        let request = get(&server.url("/hang"));
        async move { worker.fetch(request).await }
    });
    sleep(Duration::from_millis(50)).await;

    fake.refuse(NetworkError {
        obsolete: true,
        ..tor_error("stream refused: software deprecated")
    });
    let error = worker.fetch(get(&server.url("/"))).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);

    let error = timeout(PROMPTLY, pending)
        .await
        .unwrap()
        .unwrap()
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);
    let error = worker.fetch(get(&server.url("/"))).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);
    while worker.accept_log().await.is_ok() {}
    let error = worker.accept_log().await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);
    let direct = AnonRpcWorker::direct_for_tests();
    let response = direct.fetch(get(&server.url("/"))).await.unwrap();
    assert_eq!(response.status(), 200);
}
