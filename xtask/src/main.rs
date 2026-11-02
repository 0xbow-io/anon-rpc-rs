//! `cargo xtask generate [--check]`: write, or check, every generated file,
//! copied file, licence copy and synced version.
//!
//! `cargo xtask audit [--report <path> --state <path> [--pinned-actions]]`:
//! check the lockfiles against the advisory databases (see `audit`).
//!
//! `cargo xtask audit message <event> <issue-url> <state> [<previous-state>]`:
//! print the Slack message for a change to the tracking issue.

#![forbid(unsafe_code)]

mod audit;
mod contract;
mod copies;
mod error_code;
mod ffi;
mod ffigen;
mod fixtures;
mod jni;
mod notices;
mod tor_kinds;
mod version;
mod wire;

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::ExitCode,
};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let check = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["generate"] => false,
        ["generate", "--check"] => true,
        ["audit"] => return audit(None, None, false),
        ["audit", "--report", report, "--state", state] => {
            return audit(Some(Path::new(report)), Some(Path::new(state)), false);
        }
        [
            "audit",
            "--report",
            report,
            "--state",
            state,
            "--pinned-actions",
        ] => {
            return audit(Some(Path::new(report)), Some(Path::new(state)), true);
        }
        ["audit", "message", event, issue, state] => return message(event, issue, state, None),
        ["audit", "message", event, issue, state, previous] => {
            return message(event, issue, state, Some(previous));
        }
        _ => {
            eprintln!(
                "usage: cargo xtask generate [--check]\n       \
                 cargo xtask audit [--report <path> --state <path> [--pinned-actions]]\n       \
                 cargo xtask audit message <event> <issue-url> <state> [<previous-state>]"
            );
            return ExitCode::FAILURE;
        }
    };
    match generate(check) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

/// Exits with 0 when no advisory needs action, 1 when one does, and 2 when
/// the audit could not run.
fn audit(report: Option<&Path>, state: Option<&Path>, pinned_actions: bool) -> ExitCode {
    match audit::run(&root(), report, state, pinned_actions) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::from(2)
        }
    }
}

/// Prints the incoming-webhook payload for `event` on the issue at `issue`,
/// from the state files `cargo xtask audit --state` writes.
fn message(event: &str, issue: &str, state: &str, previous: Option<&str>) -> ExitCode {
    let read = |path: &str| -> Result<serde_json::Value, String> {
        let text = fs::read_to_string(path).map_err(|e| format!("read {path}: {e}"))?;
        serde_json::from_str(&text).map_err(|e| format!("parse {path}: {e}"))
    };
    let payload = read(state).and_then(|current| {
        let previous = previous.map(read).transpose()?;
        audit::message(event, issue, &current, previous.as_ref())
    });
    match payload {
        Ok(payload) => {
            println!("{payload}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

/// Every generated file and its contents.
fn outputs(root: &Path) -> Result<Vec<(&'static str, String)>, String> {
    let header = ffi::header(root)?;
    let bindings = ffigen::bindings(root, &header)?;
    let native = jni::kotlin_native(&header)?;
    let typescript_wire = wire::typescript::render();
    copies::check_error_codes(root)?;
    copies::check_modeled_keys(root)?;
    copies::check_reserved_keys(root)?;
    let mut outputs = vec![
        ("crates/anon-rpc-c-abi/include/anon_rpc.h", header),
        ("packages/flutter/lib/src/bindings.g.dart", bindings),
        (
            "packages/swift/Sources/AnonRpc/Generated/ErrorCode.swift",
            error_code::swift(),
        ),
        (
            "packages/swift/Sources/AnonRpc/Generated/Wire.swift",
            wire::swift::render(),
        ),
        (
            "packages/kotlin/anon-rpc/src/main/kotlin/anonrpc/generated/ErrorCode.kt",
            error_code::kotlin(),
        ),
        (
            "packages/kotlin/anon-rpc/src/main/kotlin/anonrpc/generated/Native.kt",
            native,
        ),
        (
            "packages/kotlin/anon-rpc/src/main/kotlin/anonrpc/Wire.kt",
            wire::kotlin::render(),
        ),
        (
            "packages/kotlin/anon-rpc/src/main/cpp/anon_rpc_jni.c",
            jni::c_adapter(),
        ),
        (
            "packages/flutter/lib/src/error_code.g.dart",
            error_code::dart(),
        ),
        ("packages/flutter/lib/src/wire.g.dart", wire::dart::render()),
        (
            "packages/node/src/error-code.g.ts",
            error_code::typescript(),
        ),
        ("packages/node/src/wire.g.ts", typescript_wire.clone()),
        (
            "packages/react-native/src/error-code.g.ts",
            error_code::typescript(),
        ),
        ("packages/react-native/src/wire.g.ts", typescript_wire),
        (
            "packages/swift/Sources/AnonRpc/Generated/TorKinds.swift",
            tor_kinds::swift(),
        ),
        (
            "packages/kotlin/anon-rpc/src/main/kotlin/anonrpc/TorKinds.kt",
            tor_kinds::kotlin(),
        ),
        (
            "packages/flutter/lib/src/tor_kinds.g.dart",
            tor_kinds::dart(),
        ),
        ("packages/node/src/tor-kinds.g.ts", tor_kinds::typescript()),
        (
            "packages/react-native/src/tor-kinds.g.ts",
            tor_kinds::typescript(),
        ),
        (
            "impl/harness-core/src/tor-kinds.g.ts",
            tor_kinds::typescript(),
        ),
    ];
    for (path, source) in copies::COPIES {
        outputs.push((path, copies::copy(root, path, source)?));
    }
    let mut built = Vec::new();
    for (path, package, bundle) in fixtures::BUILT {
        built.push((*path, fixtures::build(root, package, bundle)?));
    }
    outputs.push((fixtures::MANIFEST, fixtures::manifest(root, &built)?));
    outputs.extend(built);
    outputs.push((fixtures::PRELUDE_PLAIN, fixtures::prelude_plain(root)?));
    outputs.push((contract::ARTIFACT, contract::artifact(root)?));
    outputs.push((notices::PATH, notices::render(root)?));
    let generated: Vec<&str> = outputs.iter().map(|(path, _)| *path).collect();
    outputs.push((ATTRIBUTES, attributes(root, &generated)?));
    for path in version::MANIFESTS {
        outputs.push((path, version::synced(root, path)?));
    }
    for path in version::DOCS {
        outputs.push((path, version::doc_synced(root, path)?));
    }
    let license = copies::license(root)?;
    for path in copies::LICENSES {
        outputs.push((path, license.clone()));
    }
    Ok(outputs)
}

const ATTRIBUTES: &str = ".gitattributes";
const GENERATED: &str = " linguist-generated=true";

/// `.gitattributes` with its own lines, then one marking each of
/// `generated`.
fn attributes(root: &Path, generated: &[&str]) -> Result<String, String> {
    let current = fs::read_to_string(root.join(ATTRIBUTES)).unwrap_or_default();
    let mut out: String = current
        .lines()
        .filter(|line| !line.ends_with(GENERATED))
        .map(|line| format!("{line}\n"))
        .collect();
    for path in generated {
        out.push_str(&format!("{path}{GENERATED}\n"));
    }
    Ok(out)
}

/// Render every generated file and write it, or with `check` report each
/// one that differs. Returns whether everything was current.
fn generate(check: bool) -> Result<bool, String> {
    let root = root();
    let (mut current, mut wrote) = (true, false);
    for (path, contents) in outputs(&root)? {
        let file = root.join(path);
        if fs::read(&file).ok().as_deref() == Some(contents.as_bytes()) {
            continue;
        }
        if check {
            eprintln!("stale: {path} (run `cargo xtask generate`)");
            if path == notices::PATH {
                eprintln!("  {}", notices::STALE);
            }
            current = false;
        } else {
            write(&file, &contents)?;
            println!("wrote {path}");
            wrote = true;
        }
    }
    // A copy can be the source of a bundle built in the same pass, so a pass
    // that wrote anything is followed by another.
    if wrote {
        return generate(check);
    }
    Ok(current)
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask lives in the repository root")
        .to_path_buf()
}

fn write(file: &PathBuf, contents: &str) -> Result<(), String> {
    if let Some(parent) = file.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    }
    fs::write(file, contents).map_err(|e| format!("write {}: {e}", file.display()))
}
