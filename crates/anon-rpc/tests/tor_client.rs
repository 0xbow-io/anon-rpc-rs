#[path = "support/run.rs"]
mod run;
#[path = "support/temp.rs"]
mod temp;

use std::{fs::File, path::PathBuf, time::Duration};

use anon_rpc::{AnonRpcWorker, ErrorCode, LogArg, LogEntry, LogLevel, TorConfig, Value};
use run::run;
use temp::TempDir;

const BOOTSTRAP_LIMIT: Duration = Duration::from_secs(30);

fn corrupt_state(name: &str) -> (TempDir, TorConfig, PathBuf) {
    let dirs = TempDir::new(name);
    let config = TorConfig {
        state_dir: dirs.path().join("state"),
        cache_dir: dirs.path().join("cache"),
    };
    let state = config.state_dir.clone();
    std::fs::create_dir_all(&state).unwrap();
    std::fs::write(state.join("guards"), "null").unwrap();
    #[cfg(unix)]
    for (path, mode) in [(&state, 0o700), (&state.join("guards"), 0o600)] {
        use std::os::unix::fs::PermissionsExt as _;
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).unwrap();
    }
    (dirs, config, state)
}

fn tor_kind(error: &anon_rpc::Error) -> Option<&str> {
    error
        .details()
        .iter()
        .find_map(|(name, value)| match value {
            Value::String(kind) if name == "torKind" => Some(kind.as_str()),
            _ => None,
        })
}

#[cfg(unix)]
#[test]
fn moves_state_the_client_cannot_load_aside_and_bootstraps_again() {
    use std::os::unix::fs::MetadataExt as _;

    let (_dirs, config, state) = corrupt_state("moves-state");
    let lock = state.join("state.lock");
    let inode = File::create(&lock).unwrap().metadata().unwrap().ino();
    let worker = AnonRpcWorker::tor(config);

    let moved = LogEntry {
        level: LogLevel::Warn,
        args: vec![LogArg::String(
            "moved Tor state guards that could not be loaded to guards.0".to_owned(),
        )],
    };
    let mut seen_move = false;
    run(BOOTSTRAP_LIMIT, async {
        // Bound: BOOTSTRAP_LIMIT ends the wait.
        loop {
            let entry = worker.accept_log().await.unwrap();
            if entry == moved {
                seen_move = true;
            } else if seen_move && format!("{:?}", entry.args).contains("Tor bootstrap: ") {
                break;
            }
        }
    })
    .expect("the client to bootstrap again after the move");

    assert_eq!(
        std::fs::read_to_string(state.join("guards.0")).unwrap(),
        "null"
    );
    assert_eq!(std::fs::metadata(&lock).unwrap().ino(), inode);
    worker.close();
}

#[test]
fn moves_nothing_while_another_handle_holds_the_state_lock() {
    let (_dirs, config, state) = corrupt_state("held-lock");
    let lock = File::create(state.join("state.lock")).unwrap();
    lock.try_lock().unwrap();

    let worker = AnonRpcWorker::tor(config);
    let error = run(BOOTSTRAP_LIMIT, worker.ready()).unwrap().unwrap_err();

    assert_eq!(error.code(), ErrorCode::PermissionDenied);
    assert_eq!(tor_kind(&error), Some("PersistentStateCorrupted"));
    assert_eq!(
        std::fs::read_to_string(state.join("guards")).unwrap(),
        "null"
    );
    assert!(!state.join("guards.0").exists());
}
