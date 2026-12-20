use std::{env, path::Path};

use serde_json::Value;

use super::{output, run_ok};

fn cargo() -> String {
    env::var("CARGO").unwrap_or_else(|_| "cargo".into())
}

pub struct Refreshed {
    pub to: Option<String>,
}

pub fn refresh(root: &Path, name: &str, version: &str) -> Result<Option<Refreshed>, String> {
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
        match words.as_slice() {
            ["Updating" | "Downgrading", n, f, "->", to, ..] if *n == name && from(f) => {
                let to = Some(to.trim_start_matches('v').to_owned());
                return Ok(Some(Refreshed { to }));
            }
            ["Removing", n, f, ..] if *n == name && from(f) => {
                return Ok(Some(Refreshed { to: None }));
            }
            _ => {}
        }
    }
    Ok(None)
}

pub fn reached_from(root: &Path, spec: &str) -> Result<Vec<String>, String> {
    let cargo = cargo();
    let metadata: Value = serde_json::from_str(&run_ok(
        root,
        &cargo,
        &["metadata", "--format-version", "1", "--no-deps"],
    )?)
    .map_err(|e| format!("parse cargo metadata: {e}"))?;
    let mut members = Vec::new();
    let packages = metadata.get("packages").and_then(Value::as_array);
    for member in packages.into_iter().flatten() {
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
