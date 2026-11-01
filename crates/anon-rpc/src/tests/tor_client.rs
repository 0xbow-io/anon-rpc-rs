//! Arti clients in fresh temporary directories: sharing by directory, and
//! state Arti cannot load.

use std::{fs::File, path::PathBuf, sync::Arc};

use tempfile::TempDir;

use crate::{AnonRpcWorker, ErrorCode, TorConfig, Value, tor::SharedClient};

/// Directories whose `state/guards.json` holds `null`, which Arti fails to
/// load as guards when the client bootstraps.
fn corrupt_state() -> (TempDir, TorConfig, PathBuf) {
    let dirs = tempfile::tempdir().unwrap();
    let config = TorConfig {
        state_dir: dirs.path().join("state"),
        cache_dir: dirs.path().join("cache"),
    };
    let state = config.state_dir.join("state");
    std::fs::create_dir_all(&state).unwrap();
    std::fs::write(state.join("guards.json"), "null").unwrap();
    // Arti refuses state that others can read.
    #[cfg(unix)]
    for (path, mode) in [
        (&config.state_dir, 0o700),
        (&state, 0o700),
        (&state.join("guards.json"), 0o600),
    ] {
        use std::os::unix::fs::PermissionsExt as _;
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).unwrap();
    }
    (dirs, config, state)
}

fn tor_kind(error: &crate::Error) -> Option<&str> {
    error
        .details()
        .iter()
        .find_map(|(name, value)| match value {
            Value::String(kind) if name == "torKind" => Some(kind.as_str()),
            _ => None,
        })
}

#[cfg(unix)]
#[tokio::test]
async fn moves_state_arti_cannot_load_aside_and_bootstraps_a_new_client() {
    use std::os::unix::fs::MetadataExt as _;

    let (_dirs, config, state) = corrupt_state();
    let lock = state.join("state.lock");
    let inode = File::create(&lock).unwrap().metadata().unwrap().ino();
    let worker = AnonRpcWorker::tor(config);

    // Arti fetches a directory only once it has loaded the client's state,
    // so a directory status after the move is the new client's, past the load.
    let moved = crate::LogEntry::warn(
        "moved Tor state guards.json that Arti could not load to guards.json.0",
    );
    let mut seen_move = false;
    tokio::time::timeout(std::time::Duration::from_secs(30), async {
        loop {
            let entry = worker.accept_log().await.unwrap();
            if entry == moved {
                seen_move = true;
            } else if seen_move && format!("{:?}", entry.args).contains("directory is ") {
                break;
            }
        }
    })
    .await
    .expect("the new client to load its state and fetch a directory");

    assert_eq!(
        std::fs::read_to_string(state.join("guards.json.0")).unwrap(),
        "null"
    );
    assert_eq!(std::fs::metadata(&lock).unwrap().ino(), inode);
}

#[tokio::test]
async fn moves_nothing_while_another_handle_holds_the_state_lock() {
    let (_dirs, config, state) = corrupt_state();
    let lock = File::create(state.join("state.lock")).unwrap();
    lock.try_lock().unwrap();

    let error = AnonRpcWorker::tor(config).ready().await.unwrap_err();

    assert_eq!(error.code(), ErrorCode::PermissionDenied);
    assert_eq!(tor_kind(&error), Some("PersistentStateCorrupted"));
    assert_eq!(
        std::fs::read_to_string(state.join("guards.json")).unwrap(),
        "null"
    );
    assert!(!state.join("guards.json.0").exists());
}

#[tokio::test]
async fn a_worker_shares_a_live_client_whose_bootstrap_failed() {
    let (_dirs, config, state) = corrupt_state();
    let lock = File::create(state.join("state.lock")).unwrap();
    lock.try_lock().unwrap();
    let held = SharedClient::for_config(config.clone()).unwrap();

    let error = AnonRpcWorker::tor(config.clone())
        .ready()
        .await
        .unwrap_err();

    assert_eq!(tor_kind(&error), Some("PersistentStateCorrupted"));
    assert!(Arc::ptr_eq(
        &held,
        &SharedClient::for_config(config).unwrap()
    ));
}

#[cfg(unix)]
#[tokio::test]
async fn a_symlinked_directory_shares_one_client() {
    let dirs = tempfile::tempdir().unwrap();
    let link = dirs.path().join("link");
    std::os::unix::fs::symlink(dirs.path(), &link).unwrap();
    let config = |root: PathBuf| TorConfig {
        state_dir: root.join("state"),
        cache_dir: root.join("cache"),
    };

    let direct = SharedClient::for_config(config(dirs.path().into())).unwrap();
    let linked = SharedClient::for_config(config(link)).unwrap();

    assert!(Arc::ptr_eq(&direct, &linked));
}

#[test]
fn a_relative_directory_keys_the_registry_by_its_absolute_path() {
    let config = TorConfig {
        state_dir: "no-such-dir/state".into(),
        cache_dir: "no-such-dir/cache".into(),
    };

    let key = config.key();

    assert_eq!(
        key.state_dir,
        std::env::current_dir()
            .unwrap()
            .canonicalize()
            .unwrap()
            .join("no-such-dir/state")
    );
}

#[test]
fn a_directory_past_one_yet_to_be_created_keys_the_registry_as_created() {
    let dirs = tempfile::tempdir().unwrap();
    let config = TorConfig {
        state_dir: dirs.path().join("new/../state"),
        cache_dir: dirs.path().join("new/../cache"),
    };

    let key = config.key();

    assert_eq!(
        key.state_dir,
        dirs.path().canonicalize().unwrap().join("state")
    );
}
