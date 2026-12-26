use std::{collections::BTreeSet, path::Path, process::Command};

use super::semver::Version;
use json::Value;

use super::version;

pub const CARGO_LOCKFILE: &str = "Cargo.lock";

pub const LOCKFILES: &[&str] = &[
    "impl/bun.lock",
    "impl/site/bun.lock",
    "impl/third_party/kpstreams-server/bun.lock",
    "packages/node/bun.lock",
    "packages/react-native/bun.lock",
    "packages/react-native/example/bun.lock",
    "packages/react-native/example-legacy/bun.lock",
    "packages/flutter/pubspec.lock",
    "packages/flutter/example/pubspec.lock",
    "packages/flutter_http/pubspec.lock",
    "packages/kotlin/anon-rpc/gradle.lockfile",
    "packages/kotlin/anon-rpc-okhttp/gradle.lockfile",
];

pub const RELEASED_LOCKFILES: &[&str] = &[
    CARGO_LOCKFILE,
    "crates/anon-rpc-alloy/Cargo.lock",
    "crates/anon-rpc-tower/Cargo.lock",
    "packages/flutter/pubspec.lock",
    "packages/flutter_http/pubspec.lock",
    "packages/kotlin/anon-rpc/gradle.lockfile",
    "packages/kotlin/anon-rpc-okhttp/gradle.lockfile",
];

pub struct Hit {
    pub lockfile: String,
    pub package: String,
    pub version: String,
    pub id: String,
    pub aliases: Vec<String>,
    pub title: String,
    pub severity: Option<String>,
    pub informational: Option<String>,
    affected: Vec<Value>,
}

impl Hit {
    pub fn affects(&self, version: &Version) -> bool {
        self.affected.iter().any(|affected| {
            let listed = affected["versions"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|v| v.as_str().and_then(super::version))
                .any(|v| v == *version);
            listed
                || affected["ranges"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .any(|range| in_range(range, version))
        })
    }

    pub fn fixed_in(&self) -> Option<String> {
        let current =
            version(&self.version).filter(|_| !self.lockfile.ends_with("gradle.lockfile"));
        let fixes: BTreeSet<String> = self
            .affected
            .iter()
            .flat_map(|affected| affected["ranges"].as_array().cloned().unwrap_or_default())
            .filter(|range| range.get("type").and_then(Value::as_str) != Some("GIT"))
            .flat_map(|range| {
                range
                    .get("events")
                    .and_then(Value::as_array)
                    .cloned()
                    .unwrap_or_default()
            })
            .filter_map(|event| {
                event
                    .get("fixed")
                    .and_then(Value::as_str)
                    .map(str::to_owned)
            })
            .filter(|fixed| match (version(fixed), &current) {
                (Some(fixed), Some(current)) => fixed > *current && !self.affects(&fixed),
                _ => true,
            })
            .collect();
        (!fixes.is_empty()).then(|| fixes.into_iter().collect::<Vec<_>>().join(" or "))
    }
}

fn in_range(range: &Value, version: &Version) -> bool {
    if range["type"] == "GIT" {
        return false;
    }
    let mut events: Vec<(Version, String)> = range["events"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|event| {
            let (kind, at) = event.as_object()?.iter().next()?;
            let at = match at.as_str()? {
                "0" => Version::new(0, 0, 0),
                at => super::version(at)?,
            };
            Some((at, kind.clone()))
        })
        .collect();
    events.sort_by(|a, b| a.0.cmp(&b.0));
    let limits: Vec<&Version> = events
        .iter()
        .filter(|(_, kind)| kind == "limit")
        .map(|(at, _)| at)
        .collect();
    let unbounded = range["events"]
        .as_array()
        .into_iter()
        .flatten()
        .any(|event| event["limit"] == "*");
    let below_limit = limits.is_empty() || unbounded || limits.iter().any(|limit| version < *limit);
    below_limit
        && events
            .iter()
            .fold(false, |affected, (at, kind)| match kind.as_str() {
                "introduced" if version >= at => true,
                "fixed" if version >= at => false,
                "last_affected" if version > at => false,
                _ => affected,
            })
}

pub fn scan(root: &Path) -> Result<Vec<Hit>, String> {
    let mut args = vec![
        "scan",
        "source",
        "--format",
        "json",
        "--config",
        "/dev/null",
    ];
    let cargo_lockfiles = super::run_ok(root, "git", &["ls-files", "--", "*Cargo.lock"])?;
    for lockfile in cargo_lockfiles.lines().chain(LOCKFILES.iter().copied()) {
        args.extend(["-L", lockfile]);
    }
    let run = Command::new("osv-scanner")
        .args(&args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("run osv-scanner: {e}"))?;
    let stderr = String::from_utf8_lossy(&run.stderr);
    if !matches!(run.status.code(), Some(0 | 1)) {
        return Err(format!("osv-scanner failed ({}):\n{stderr}", run.status));
    }
    let report: Value = json::from_slice(&run.stdout)
        .map_err(|e| format!("parse osv-scanner's output ({e}):\n{stderr}"))?;
    hits(root, &report)
}

pub fn is_cargo(lockfile: &str) -> bool {
    lockfile == CARGO_LOCKFILE || lockfile.ends_with("/Cargo.lock")
}

fn hits(root: &Path, report: &Value) -> Result<Vec<Hit>, String> {
    let prefix = format!("{}/", root.display());
    let mut hits = Vec::new();
    for result in report["results"].as_array().into_iter().flatten() {
        let path = result
            .pointer("/source/path")
            .and_then(Value::as_str)
            .unwrap_or_default();
        let lockfile = path.strip_prefix(&prefix).unwrap_or(path);
        for package in result["packages"].as_array().into_iter().flatten() {
            package_hits(lockfile, package, &mut hits)?;
        }
    }
    Ok(hits)
}

fn package_hits(lockfile: &str, package: &Value, hits: &mut Vec<Hit>) -> Result<(), String> {
    let name = text(&package["package"], "name")?;
    let vulnerabilities = package["vulnerabilities"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let groups = package["groups"].as_array().cloned().unwrap_or_default();
    for vulnerability in &vulnerabilities {
        let id = vulnerability["id"].as_str().unwrap_or_default();
        let grouped = groups.iter().any(|group| {
            group["ids"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|g| g == id)
        });
        if !grouped {
            return Err(format!(
                "osv-scanner's output lists {id} for {name} in no group"
            ));
        }
    }
    for group in &groups {
        let (vulnerability, id, aliases) = advisory(&name, group, &vulnerabilities)?;
        let affected: Vec<Value> = vulnerability["affected"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|affected| {
                affected.pointer("/package/name").and_then(Value::as_str) == Some(name.as_str())
            })
            .cloned()
            .collect();
        hits.push(Hit {
            lockfile: lockfile.to_owned(),
            package: name.clone(),
            version: text(&package["package"], "version")?,
            title: vulnerability["summary"].as_str().unwrap_or(&id).to_owned(),
            severity: vulnerability
                .pointer("/database_specific/severity")
                .and_then(Value::as_str)
                .map(str::to_lowercase)
                .or_else(|| {
                    let score = group["max_severity"].as_str()?.parse().ok()?;
                    level(score).map(str::to_owned)
                }),
            informational: affected.iter().find_map(|affected| {
                affected
                    .pointer("/database_specific/informational")
                    .and_then(Value::as_str)
                    .map(str::to_owned)
            }),
            affected,
            id,
            aliases,
        });
    }
    Ok(())
}

fn advisory<'a>(
    name: &str,
    group: &Value,
    vulnerabilities: &'a [Value],
) -> Result<(&'a Value, String, Vec<String>), String> {
    let strings = |key: &str| -> Vec<String> {
        group[key]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|v| v.as_str().map(str::to_owned))
            .collect()
    };
    let grouped = strings("ids");
    let Some(vulnerability) = vulnerabilities.iter().find(|v| {
        v.get("id")
            .and_then(Value::as_str)
            .is_some_and(|id| grouped.iter().any(|g| g == id))
    }) else {
        return Err(format!(
            "osv-scanner's output groups {grouped:?} for {name}, which match none of its advisories"
        ));
    };
    let id = text(vulnerability, "id")?;
    let mut aliases: Vec<String> = grouped.into_iter().filter(|other| *other != id).collect();
    for alias in strings("aliases") {
        if alias != id && !aliases.contains(&alias) {
            aliases.push(alias);
        }
    }
    Ok((vulnerability, id, aliases))
}

fn level(score: f64) -> Option<&'static str> {
    match score {
        s if s >= 9.0 => Some("critical"),
        s if s >= 7.0 => Some("high"),
        s if s >= 4.0 => Some("moderate"),
        s if s > 0.0 => Some("low"),
        _ => None,
    }
}

fn text(value: &Value, key: &str) -> Result<String, String> {
    value[key]
        .as_str()
        .map(str::to_owned)
        .ok_or_else(|| format!("osv-scanner's output has no {key} in {value}"))
}

#[cfg(test)]
mod tests {
    use super::{CARGO_LOCKFILE, Path, Version, hits, in_range, level};
    use crate::audit::vectors::{cases, text, texts};

    #[test]
    fn levels() {
        for case in cases("level") {
            let score = case["score"].as_f64().unwrap();
            assert_eq!(level(score), case["level"].as_str(), "{score}");
        }
    }

    #[test]
    fn ranges() {
        for case in cases("in_range") {
            let version = Version::parse(case["version"].as_str().unwrap()).unwrap();
            let affected = case["affected"].as_bool().unwrap();
            assert_eq!(in_range(&case["range"], &version), affected, "{case}");
        }
    }

    #[test]
    fn reports() {
        for case in cases("hits") {
            let name = case["name"].as_str().unwrap();
            let found = hits(Path::new("/repo"), &case["report"]);
            if case["error"] == true {
                assert!(found.is_err(), "{name}");
                continue;
            }
            let found: Vec<(String, Vec<String>, String)> = found
                .unwrap()
                .into_iter()
                .map(|hit| (hit.id, hit.aliases, hit.lockfile))
                .collect();
            let expected: Vec<(String, Vec<String>, String)> = case["hits"]
                .as_array()
                .unwrap()
                .iter()
                .map(|hit| {
                    let lockfile = hit["lockfile"].as_str().unwrap_or(CARGO_LOCKFILE);
                    (
                        text(&hit["id"]),
                        texts(&hit["aliases"]),
                        lockfile.to_owned(),
                    )
                })
                .collect();
            assert_eq!(found, expected, "{name}");
        }
    }
}
