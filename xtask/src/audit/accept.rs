//! dependency-audit.toml: the advisories this repository accepts, each with
//! the facts it was accepted on.

use std::{fs, path::Path};

use super::{Audit, Fix, Stale, osv::LOCKFILES, registry};

pub const FILE: &str = "dependency-audit.toml";

/// One `[[accept]]` entry.
pub struct Entry {
    id: String,
    package: String,
    versions: Vec<String>,
    lockfiles: Vec<String>,
    via: Vec<String>,
    /// The requirements that hold the fix back, or `None` when no release
    /// fixes it.
    blocked_by: Option<Vec<Requirement>>,
    review_by: String,
    reason: String,
}

/// A blocking requirement, as `<package> requires <dependency> <req>`: the
/// newest release of `package` has to keep requiring `req` for the
/// acceptance to hold.
struct Requirement {
    package: String,
    dependency: String,
    req: String,
}

fn requirement(text: &str) -> Option<Requirement> {
    let (package, rest) = text.split_once(" requires ")?;
    let (dependency, req) = rest.split_once(' ')?;
    let name = |n: &str| !n.is_empty() && n.chars().all(|c| c.is_ascii_graphic());
    (name(package) && name(dependency) && !req.trim().is_empty()).then(|| Requirement {
        package: package.to_owned(),
        dependency: dependency.to_owned(),
        req: req.trim().to_owned(),
    })
}

pub fn read(root: &Path) -> Result<Vec<Entry>, String> {
    let text = match fs::read_to_string(root.join(FILE)) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("read {FILE}: {e}")),
    };
    let table: toml::Table = text.parse().map_err(|e| format!("parse {FILE}: {e}"))?;
    let mut entries = Vec::new();
    for entry in table
        .get("accept")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
    {
        let string = |key: &str| {
            entry
                .get(key)
                .and_then(toml::Value::as_str)
                .map(str::to_owned)
        };
        // A list of strings, or `None` when the key is absent.
        let strings = |key: &str| -> Result<Option<Vec<String>>, String> {
            let Some(value) = entry.get(key) else {
                return Ok(None);
            };
            let mut list = value
                .as_array()
                .and_then(|list| {
                    list.iter()
                        .map(|v| v.as_str().map(str::to_owned))
                        .collect::<Option<Vec<_>>>()
                })
                .ok_or(format!(
                    "{FILE}: an entry's {key} must be a list of strings"
                ))?;
            list.sort();
            list.dedup();
            Ok(Some(list))
        };
        let id = string("id").ok_or(format!("{FILE}: an entry has no id"))?;
        let missing = |what: &str| format!("{FILE}: the entry for {id} needs {what}");
        let lockfiles = strings("lockfiles")?
            .filter(|lockfiles| !lockfiles.is_empty())
            .ok_or_else(|| missing("lockfiles"))?;
        if let Some(unknown) = lockfiles.iter().find(|l| !LOCKFILES.contains(&l.as_str())) {
            return Err(format!(
                "{FILE}: {id} names {unknown}, which the audit doesn't read"
            ));
        }
        let blocked_by = strings("blocked_by")?
            .map(|list| {
                list.iter()
                    .map(|text| {
                        requirement(text).ok_or(format!(
                            "{FILE}: {id} blocked_by entry {text:?} isn't \"<package> requires <dependency> <range>\""
                        ))
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .transpose()?;
        // The audit checks requirements on crates.io and npm, so a Cargo or
        // Bun acceptance of a fixed advisory has to name one, and a pub or
        // Gradle one names none.
        let registries = lockfiles
            .iter()
            .all(|l| l == "Cargo.lock" || l.ends_with("bun.lock"));
        match &blocked_by {
            Some(list) if registries && list.is_empty() => {
                return Err(missing("a requirement in blocked_by"));
            }
            Some(list) if !registries && !list.is_empty() => {
                return Err(format!(
                    "{FILE}: {id} blocked_by checks crates.io and npm requirements only"
                ));
            }
            _ => {}
        }
        let review_by = match entry.get("review_by") {
            Some(toml::Value::Datetime(date)) if date.time.is_none() => date.to_string(),
            _ => return Err(missing("a review_by date")),
        };
        entries.push(Entry {
            package: string("package").ok_or_else(|| missing("a package"))?,
            versions: strings("versions")?.ok_or_else(|| missing("versions"))?,
            via: strings("via")?.unwrap_or_default(),
            blocked_by,
            reason: string("reason")
                .map(|reason| reason.split_whitespace().collect::<Vec<_>>().join(" "))
                .filter(|reason| !reason.is_empty())
                .ok_or_else(|| missing("a reason"))?,
            lockfiles,
            review_by,
            id,
        });
    }
    Ok(entries)
}

/// Mark the findings each entry accepts, with what has changed since, and
/// list the entries that match nothing. `today` is an ISO 8601 date.
pub fn apply(entries: &[Entry], today: &str, audit: &mut Audit) -> Result<(), String> {
    for entry in entries {
        let matches: Vec<usize> = (0..audit.findings.len())
            .filter(|&i| {
                let finding = &audit.findings[i];
                finding.accepted.is_none()
                    && finding.package == entry.package
                    && finding.ids.contains(&entry.id)
                    && entry.lockfiles.contains(&finding.lockfile)
            })
            .collect();
        if matches.is_empty() {
            audit.stale.push(Stale {
                id: entry.id.clone(),
                package: entry.package.clone(),
            });
            continue;
        }

        let mut shared = Vec::new();
        if today > entry.review_by.as_str() {
            shared.push(format!("its review date, {}, has passed", entry.review_by));
        }
        for lockfile in &entry.lockfiles {
            if !matches
                .iter()
                .any(|&i| audit.findings[i].lockfile == *lockfile)
            {
                shared.push(format!("{lockfile} no longer has it"));
            }
        }
        let mut versions: Vec<String> = matches
            .iter()
            .map(|&i| audit.findings[i].version.clone())
            .collect();
        versions.sort();
        versions.dedup();
        if versions != entry.versions {
            shared.push(format!(
                "it locks {}, where the entry records {}",
                list(&versions),
                list(&entry.versions)
            ));
        }
        for blocker in entry.blocked_by.iter().flatten() {
            let crates = entry.lockfiles.iter().any(|l| l == "Cargo.lock");
            let (release, reqs) = registry::newest(crates, &blocker.package, &blocker.dependency)?;
            let now = reqs.join(", ");
            if now.is_empty() {
                shared.push(format!(
                    "{} {release} no longer requires {}",
                    blocker.package, blocker.dependency
                ));
            } else if now != blocker.req {
                shared.push(format!(
                    "{} {release} requires {} {now}, where the entry records {}",
                    blocker.package, blocker.dependency, blocker.req
                ));
            }
        }
        let mut via: Vec<String> = matches
            .iter()
            .flat_map(|&i| audit.findings[i].via.clone())
            .collect();
        via.sort();
        via.dedup();
        if via != entry.via {
            shared.push(format!(
                "it is pulled in by {}, where the entry records {}",
                list(&via),
                list(&entry.via)
            ));
        }

        for &i in &matches {
            let finding = &mut audit.findings[i];
            let mut lapsed = shared.clone();
            match (&entry.blocked_by, &finding.fix) {
                (_, Fix::Refresh { .. })
                | (None, Fix::None)
                | (Some(_), Fix::Blocked { .. } | Fix::Upgrade { .. }) => {}
                (None, _) => lapsed.push("a release fixes it, where the entry records none".into()),
                (Some(_), _) => lapsed.push(
                    "no release fixes it, where the entry records requirements that block one"
                        .into(),
                ),
            }
            finding.accepted = Some(entry.reason.clone());
            finding.lapsed = lapsed;
        }
    }
    Ok(())
}

fn list(names: &[String]) -> String {
    if names.is_empty() {
        "nothing".to_owned()
    } else {
        names.join(", ")
    }
}
