//! The `tracing` echo of a worker's log, in a test binary of its own.
//!
//! `tracing` caches each callsite's interest process-wide. A test running
//! on another thread can register the echo's callsite while the
//! thread-local subscriber below is invisible to it, and so cache it as
//! never enabled.

#![cfg(feature = "tor")]

use std::{
    io,
    os::unix::fs::PermissionsExt as _,
    path::Path,
    sync::{Arc, Mutex},
};

use anon_rpc::{AnonRpcWorker, ErrorCode, TorConfig};
use futures_util::FutureExt as _;

#[derive(Clone, Default)]
struct Capture(Arc<Mutex<Vec<u8>>>);

impl Capture {
    fn failures(&self) -> usize {
        let output = String::from_utf8(self.0.lock().unwrap().clone()).unwrap();
        output.matches("anon_rpc: worker failed").count()
    }
}

impl io::Write for Capture {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Directories Arti refuses, so the worker fails without touching the
/// network: the state directory's parent is writable by everyone.
fn refused(root: &Path, name: &str) -> TorConfig {
    let open = root.join(name);
    std::fs::create_dir(&open).unwrap();
    std::fs::set_permissions(&open, std::fs::Permissions::from_mode(0o777)).unwrap();
    TorConfig {
        state_dir: open.join("state"),
        cache_dir: root.join(format!("{name}-cache")),
    }
}

#[tokio::test]
async fn echoes_to_tracing_until_claimed() {
    let capture = Capture::default();
    let subscriber = tracing_subscriber::fmt()
        .with_writer({
            let capture = capture.clone();
            move || capture.clone()
        })
        .with_ansi(false)
        .finish();
    let _guard = tracing::subscriber::set_default(subscriber);
    let root = tempfile::tempdir().unwrap();

    let unclaimed = AnonRpcWorker::tor(refused(root.path(), "unclaimed"));
    let error = unclaimed.ready().await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::PermissionDenied);
    assert_eq!(capture.failures(), 1);

    let claimed = AnonRpcWorker::tor(refused(root.path(), "claimed"));
    // The first poll of `accept_log` claims the log.
    assert!(claimed.accept_log().now_or_never().is_none());
    claimed.ready().await.unwrap_err();
    assert_eq!(capture.failures(), 1);
    assert!(claimed.accept_log().await.is_ok());
}
