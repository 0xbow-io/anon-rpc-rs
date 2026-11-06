//! What a run ran on: commits, tarball hashes, browser versions, busy cores.

use serde_json::{Value, json};
use std::path::Path;
use std::process::Command;

fn output(program: &str, args: &[&str]) -> Option<String> {
    let out = Command::new(program).args(args).output().ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

/// The commit of a checkout, and whether its tree is clean.
pub fn commit(dir: &Path) -> Value {
    let dir = dir.to_string_lossy();
    json!({
        "commit": output("git", &["-C", &dir, "rev-parse", "HEAD"]),
        "dirty": output("git", &["-C", &dir, "status", "--porcelain"]).map(|s| !s.is_empty()),
    })
}

/// SHA-256 of the anon-rpc tarballs a frontend vendors.
pub fn tarballs(frontend: &Path) -> Value {
    let mut out = serde_json::Map::new();
    let Ok(entries) = std::fs::read_dir(frontend.join("vendor")) else {
        return Value::Object(out);
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.contains("anon-rpc") && name.ends_with(".tgz") {
            let hash = output("shasum", &["-a", "256", &entry.path().to_string_lossy()])
                .and_then(|line| line.split_whitespace().next().map(str::to_owned));
            out.insert(name, json!(hash));
        }
    }
    Value::Object(out)
}

/// The installed browsers' versions.
pub fn browsers() -> Value {
    json!({
        "chrome": output("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome", &["--version"]),
        "firefox": output("/Applications/Firefox.app/Contents/MacOS/firefox", &["--version"]),
    })
}
