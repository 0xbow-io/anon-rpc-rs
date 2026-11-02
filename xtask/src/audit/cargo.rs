//! What a refresh does to a locked crate, and the workspace crates that
//! compile it.

use std::{env, path::Path};

use serde_json::Value;

use super::{output, run_ok};

fn cargo() -> String {
    env::var("CARGO").unwrap_or_else(|_| "cargo".into())
}

/// What `cargo update -p name@version` does to the crate: `Some` with the
/// version it moves to, or `Some(None)` when it drops the crate. Updating
/// only that crate leaves the rest of the lockfile, such as the libc that
/// the iOS build pins, where it is.
pub fn refresh(root: &Path, name: &str, version: &str) -> Result<Option<Option<String>>, String> {
    let spec = format!("{name}@{version}");
    let (ok, _, stderr) = output(root, &cargo(), &["update", "--dry-run", "-p", &spec])?;
    if !ok {
        return Err(format!(
            "cargo update --dry-run -p {spec} failed:\n{stderr}"
        ));
    }
    for line in stderr.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        let from = |printed: &str| printed.trim_start_matches('v') == version;
        match words[..] {
            ["Updating" | "Downgrading", n, f, "->", to, ..] if n == name && from(f) => {
                return Ok(Some(Some(to.trim_start_matches('v').to_owned())));
            }
            ["Removing", n, f, ..] if n == name && from(f) => return Ok(Some(None)),
            _ => {}
        }
    }
    Ok(None)
}

/// The workspace crates whose builds compile `spec`, each resolved on its
/// own so that one crate's features don't count for another. A crate that
/// compiles it only for its tests is marked so.
pub fn reached_from(root: &Path, spec: &str) -> Result<Vec<String>, String> {
    let cargo = cargo();
    let metadata: Value = serde_json::from_str(&run_ok(
        root,
        &cargo,
        &["metadata", "--format-version", "1", "--no-deps"],
    )?)
    .map_err(|e| format!("parse cargo metadata: {e}"))?;
    let mut members = Vec::new();
    for member in metadata["packages"].as_array().into_iter().flatten() {
        let name = text(member, "name")?;
        let reaches = |edges: &str| -> Result<bool, String> {
            let args = [
                "tree",
                "--locked",
                "-p",
                &name,
                "--all-features",
                "--target",
                "all",
                "-e",
                edges,
                "-i",
                spec,
                "--depth",
                "0",
                "--prefix",
                "none",
            ];
            let (ok, stdout, stderr) = output(root, &cargo, &args)?;
            // A member whose graph lacks the crate is reported as an error;
            // any other failure means the answer is unknown.
            if !ok && !stderr.contains("did not match any packages") {
                return Err(format!("cargo tree -p {name} -i {spec} failed:\n{stderr}"));
            }
            Ok(!stdout.trim().is_empty())
        };
        if reaches("normal,build")? {
            members.push(name);
        } else if reaches("normal,build,dev")? {
            members.push(format!("{name} (tests)"));
        }
    }
    Ok(members)
}

fn text(value: &Value, key: &str) -> Result<String, String> {
    value[key]
        .as_str()
        .map(str::to_owned)
        .ok_or_else(|| format!("cargo's output has no {key} in {value}"))
}
