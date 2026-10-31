use std::time::Duration;

use http::StatusCode;
use http_body_util::BodyExt as _;
use tokio::time::{sleep, timeout};

use super::{Fake, get, read_text, serve, streaming, text};
use crate::{ErrorCode, LogEntry, tor::TorError};

const PROMPTLY: Duration = Duration::from_secs(5);

/// `/hang` never answers; `/stream` sends its headers and never ends its
/// body; anything else answers `ok`.
async fn server() -> super::Server {
    serve(|request| async move {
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
    fake.open(Err(TorError::new(
        ErrorCode::NetworkError,
        "bootstrap failed: timed out",
    )));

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
    let error = timeout(PROMPTLY, body.frame())
        .await
        .unwrap()
        .unwrap()
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
}

#[tokio::test]
async fn close_is_idempotent() {
    let worker = Fake::gated().worker();

    worker.close();
    worker.close();

    assert_eq!(worker.ready().await.unwrap_err().code(), ErrorCode::Closed);
    let error = worker.fetch(get("http://localhost:1/")).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
    assert_eq!(
        worker.accept_log().await.unwrap(),
        LogEntry::info("worker closed")
    );
    assert_eq!(
        worker.accept_log().await.unwrap_err().code(),
        ErrorCode::Closed
    );
}

#[cfg(feature = "tor")]
#[tokio::test]
async fn a_clock_skew_arti_reports_fails_ready() {
    use arti_client::status::BlockageKind;

    let blockage = "Clock is skewed. (Clock is 3 hours fast)";
    assert!(crate::tor::blocked(BlockageKind::Offline, &blockage).is_none());
    let fake = Fake::gated();
    fake.block(crate::tor::blocked(BlockageKind::ClockSkewed, &blockage).unwrap());

    let error = fake.worker().ready().await.unwrap_err();

    assert_eq!(error.code(), ErrorCode::NetworkError);
    assert_eq!(
        error.details(),
        [("torKind".into(), crate::Value::String("ClockSkew".into()))]
    );
    assert!(error.to_string().contains(blockage));
}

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

    let embedded = crate::AnonRpcWorker::from_bundle(
        b"anonRpcWorker.signalReady();".to_vec(),
        crate::BundleInit {
            storage_dir: std::path::PathBuf::new(),
            ..Default::default()
        },
    );
    assert_eq!(
        embedded.ready().await.unwrap_err().code(),
        ErrorCode::Unsupported
    );
    #[cfg(feature = "tor")]
    {
        let tor = crate::AnonRpcWorker::tor(crate::TorConfig {
            state_dir: std::path::PathBuf::new(),
            cache_dir: std::path::PathBuf::new(),
        });
        assert_eq!(
            tor.ready().await.unwrap_err().code(),
            ErrorCode::Unsupported
        );
    }
    assert_eq!(entries(), before);
}

/// The verdict holds for the process, so the test runs in a process of its
/// own.
#[tokio::test]
async fn an_obsolete_client_fails_its_workers_and_every_later_worker() {
    if !super::in_own_process(
        "tests::lifecycle::an_obsolete_client_fails_its_workers_and_every_later_worker",
    ) {
        return;
    }
    let server = server().await;
    let fake = Fake::ready();
    let first = fake.worker();
    let second = fake.worker();
    first.ready().await.unwrap();
    second.ready().await.unwrap();
    let pending = tokio::spawn({
        let second = second.clone();
        let request = get(&server.url("/hang"));
        async move { second.fetch(request).await }
    });
    sleep(Duration::from_millis(50)).await;

    fake.refuse(TorError {
        obsolete: true,
        ..TorError::new(
            ErrorCode::NetworkError,
            "stream refused: software deprecated",
        )
    });
    let error = first.fetch(get(&server.url("/"))).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);

    let error = timeout(PROMPTLY, pending)
        .await
        .unwrap()
        .unwrap()
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);
    for worker in [&first, &second] {
        let error = worker.fetch(get(&server.url("/"))).await.unwrap_err();
        assert_eq!(error.code(), ErrorCode::Unsupported);
        while worker.accept_log().await.is_ok() {}
        let error = worker.accept_log().await.unwrap_err();
        assert_eq!(error.code(), ErrorCode::Unsupported);
    }
    // A worker over the plain network is not a Tor worker.
    let plain = crate::AnonRpcWorker::plain(true);
    assert_eq!(
        plain.fetch(get(&server.url("/"))).await.unwrap().status(),
        StatusCode::OK
    );
    // A worker on other directories fails.
    #[cfg(feature = "tor")]
    {
        let dirs = tempfile::tempdir().unwrap();
        let other = crate::AnonRpcWorker::tor(crate::TorConfig {
            state_dir: dirs.path().join("state"),
            cache_dir: dirs.path().join("cache"),
        });
        assert_eq!(
            other.ready().await.unwrap_err().code(),
            ErrorCode::Unsupported
        );
    }
}
