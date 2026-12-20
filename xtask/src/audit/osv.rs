use std::{collections::BTreeSet, path::Path, process::Command};

use semver::Version;
use serde_json::Value;

use super::version;

pub const LOCKFILES: &[&str] = &[
    "Cargo.lock",
    "impl/bun.lock",
    "packages/node/bun.lock",
    "packages/react-native/bun.lock",
    "packages/react-native/example/bun.lock",
    "packages/react-native/example-legacy/bun.lock",
    "packages/flutter/pubspec.lock",
    "packages/flutter/example/pubspec.lock",
    "packages/kotlin/anon-rpc/gradle.lockfile",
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
    for lockfile in LOCKFILES {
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
    let report: Value = serde_json::from_slice(&run.stdout)
        .map_err(|e| format!("parse osv-scanner's output ({e}):\n{stderr}"))?;
    hits(&report)
}

fn hits(report: &Value) -> Result<Vec<Hit>, String> {
    let mut hits = Vec::new();
    for result in report["results"].as_array().into_iter().flatten() {
        let path = result
            .pointer("/source/path")
            .and_then(Value::as_str)
            .unwrap_or_default();
        let lockfile = LOCKFILES
            .iter()
            .find(|lockfile| path.ends_with(*lockfile))
            .map_or(path, |lockfile| lockfile);
        for package in result["packages"].as_array().into_iter().flatten() {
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
                let mut aliases: Vec<String> =
                    grouped.into_iter().filter(|other| *other != id).collect();
                for alias in strings("aliases") {
                    if alias != id && !aliases.contains(&alias) {
                        aliases.push(alias);
                    }
                }
                let affected: Vec<Value> = vulnerability["affected"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter(|affected| {
                        affected.pointer("/package/name").and_then(Value::as_str)
                            == Some(name.as_str())
                    })
                    .cloned()
                    .collect();
                hits.push(Hit {
                    lockfile: (*lockfile).to_owned(),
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
        }
    }
    Ok(hits)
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
    use serde_json::json;

    use super::{Version, hits, in_range, level};

    #[test]
    fn ranks_cvss_scores() {
        let levels: Vec<_> = [9.8, 9.0, 7.5, 4.0, 3.9, 0.0].map(level).into();
        assert_eq!(
            levels,
            [
                Some("critical"),
                Some("critical"),
                Some("high"),
                Some("moderate"),
                Some("low"),
                None
            ]
        );
    }

    #[test]
    fn reads_osv_ranges() {
        let range = json!({"type": "SEMVER", "events": [
            {"introduced": "0"}, {"fixed": "1.2.0"},
            {"introduced": "2.0.0"}, {"last_affected": "2.0.3"},
        ]});
        let affected = |v: &str| in_range(&range, &Version::parse(v).unwrap());
        assert!(affected("1.1.9"));
        assert!(!affected("1.2.0"));
        assert!(!affected("1.9.0"));
        assert!(affected("2.0.3"));
        assert!(!affected("2.0.4"));

        let limited =
            json!({"type": "SEMVER", "events": [{"introduced": "1.0.0"}, {"limit": "1.5.0"}]});
        assert!(in_range(&limited, &Version::parse("1.4.9").unwrap()));
        assert!(!in_range(&limited, &Version::parse("1.5.0").unwrap()));
        let limits = json!({"type": "SEMVER", "events": [
            {"introduced": "0"}, {"limit": "1.0.0"}, {"limit": "2.0.0"},
        ]});
        assert!(in_range(&limits, &Version::parse("1.5.0").unwrap()));
        assert!(!in_range(&limits, &Version::parse("2.0.0").unwrap()));
        let unbounded = json!({"type": "SEMVER", "events": [
            {"introduced": "0"}, {"limit": "1.0.0"}, {"limit": "*"},
        ]});
        assert!(in_range(&unbounded, &Version::parse("2.0.0").unwrap()));
    }

    #[test]
    fn fails_on_advisories_no_group_accounts_for() {
        let report = |groups: serde_json::Value| {
            json!({"results": [{"source": {"path": "/repo/Cargo.lock"}, "packages": [{
                "package": {"name": "a", "version": "1.0.0"},
                "vulnerabilities": [
                    {"id": "RUSTSEC-2026-0001", "summary": "s"},
                    {"id": "GHSA-xxxx-xxxx-xxxx", "summary": "s"},
                ],
                "groups": groups,
            }]}]})
        };
        let found = hits(&report(
            json!([{"ids": ["RUSTSEC-2026-0001", "GHSA-xxxx-xxxx-xxxx"]}]),
        ))
        .unwrap();
        assert_eq!(found[0].id, "RUSTSEC-2026-0001");
        assert_eq!(found[0].aliases, ["GHSA-xxxx-xxxx-xxxx"]);
        assert!(hits(&report(json!([{"ids": ["RUSTSEC-2026-0001"]}]))).is_err());
        assert!(hits(&report(json!([{"ids": ["RUSTSEC-2026-0002"]}]))).is_err());
        assert!(hits(&report(json!([]))).is_err());
    }
}
