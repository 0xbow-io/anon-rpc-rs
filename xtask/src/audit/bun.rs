use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use serde_json::Value;

use super::output;

type Package = (String, String);

pub struct Project {
    pub fixes: BTreeMap<Package, String>,
    pub blocked: BTreeMap<Package, Vec<String>>,
    dependents: Dependents,
}

pub fn project(root: &Path, project: &str) -> Result<Project, String> {
    let dir = root.join(project);
    let (_, json, stderr) = output(&dir, "bun", &["audit", "fix", "--dry-run", "--json"])?;
    let plan: Value = serde_json::from_str(&json)
        .map_err(|e| format!("parse `bun audit fix --dry-run` in {project} ({e}):\n{stderr}"))?;
    let key = |entry: &Value| -> Option<Package> {
        Some((
            entry["name"].as_str()?.to_owned(),
            entry["from"].as_str()?.to_owned(),
        ))
    };
    let mut fixes = BTreeMap::new();
    for fix in plan
        .get("fixes")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        if let (Some(key), Some(to)) = (key(fix), fix["to"].as_str()) {
            fixes.insert(key, to.to_owned());
        }
    }
    let mut blocked = BTreeMap::new();
    for entry in plan
        .get("blocked")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        let blockers = entry["blockers"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|b| {
                let (dependent, range) = (b["dependent"].as_str()?, b["range"].as_str()?);
                Some(format!("{dependent} requires {range}"))
            })
            .collect();
        if let Some(key) = key(entry) {
            blocked.insert(key, blockers);
        }
    }
    Ok(Project {
        fixes,
        blocked,
        dependents: dependents(root, project)?,
    })
}

impl Project {
    pub fn via(&self, name: &str, version: &str) -> Vec<String> {
        let mut via = BTreeSet::new();
        let mut queue = vec![(name.to_owned(), version.to_owned())];
        let mut seen = BTreeSet::new();
        // Bound: a package is expanded once, when it first joins `seen`, and the lockfile is finite.
        while let Some(package) = queue.pop() {
            if !seen.insert(package.clone()) {
                continue;
            }
            for dependent in self.dependents.get(&package).into_iter().flatten() {
                match dependent {
                    Ok(package) => queue.push(package.clone()),
                    Err(ours) => {
                        via.insert(ours.clone());
                    }
                }
            }
        }
        via.into_iter().collect()
    }
}

type Dependents = BTreeMap<Package, Vec<Result<Package, String>>>;

struct Lock<'a> {
    packages: &'a serde_json::Map<String, Value>,
}

impl Lock<'_> {
    fn locked(&self, key: &str) -> Option<Package> {
        let spec = self.packages.get(key)?.get(0)?.as_str()?;
        let (name, version) = spec.rsplit_once('@')?;
        Some((name.to_owned(), version.to_owned()))
    }

    fn resolve(&self, key: &str, dependency: &str) -> Option<Package> {
        let segments = segments(key);
        (0..=segments.len()).rev().find_map(|depth| {
            let mut path = segments.get(..depth)?.to_vec();
            path.push(dependency);
            self.locked(&path.join("/"))
        })
    }
}

fn dependents(root: &Path, project: &str) -> Result<Dependents, String> {
    let path = format!("{project}/bun.lock");
    let text = fs::read_to_string(root.join(&path)).map_err(|e| format!("read {path}: {e}"))?;
    let lock: Value = serde_json::from_str(&strip_trailing_commas(&text))
        .map_err(|e| format!("parse {path}: {e}"))?;
    let packages = lock
        .get("packages")
        .and_then(Value::as_object)
        .ok_or(format!("{path} has no packages"))?;
    let resolver = Lock { packages };
    let mut dependents = Dependents::new();
    let workspaces = lock.get("workspaces").and_then(Value::as_object);
    for (path, workspace) in workspaces.into_iter().flatten() {
        workspace_dependents(&resolver, path, workspace, &mut dependents);
    }
    for (key, entry) in packages {
        package_dependents(&resolver, key, entry, &mut dependents);
    }
    Ok(dependents)
}

fn workspace_dependents(
    lock: &Lock<'_>,
    path: &str,
    workspace: &Value,
    dependents: &mut Dependents,
) {
    let prefix = workspace
        .get("name")
        .and_then(Value::as_str)
        .filter(|_| !path.is_empty())
        .unwrap_or("");
    for (kind, dev) in [
        ("dependencies", ""),
        ("optionalDependencies", ""),
        ("peerDependencies", ""),
        ("devDependencies", " (dev)"),
    ] {
        let names = workspace.get(kind).and_then(Value::as_object);
        for name in names.into_iter().flatten().map(|(n, _)| n) {
            let via = if path.is_empty() {
                format!("{name}{dev}")
            } else {
                format!("{path}: {name}{dev}")
            };
            if let Some(target) = lock.resolve(prefix, name) {
                dependents.entry(target).or_default().push(Err(via));
            }
        }
    }
}

fn package_dependents(lock: &Lock<'_>, key: &str, entry: &Value, dependents: &mut Dependents) {
    let Some((name, version)) = lock.locked(key) else {
        return;
    };
    if version.starts_with("workspace:") {
        return;
    }
    let dependent = if version.starts_with(|c: char| c.is_ascii_digit()) {
        Ok((name.clone(), version))
    } else {
        Err(name)
    };
    for kind in ["dependencies", "optionalDependencies", "peerDependencies"] {
        let names = entry
            .get(2)
            .and_then(|meta| meta.get(kind))
            .and_then(Value::as_object);
        for dependency in names.into_iter().flatten().map(|(n, _)| n) {
            if let Some(target) = lock.resolve(key, dependency) {
                dependents
                    .entry(target)
                    .or_default()
                    .push(dependent.clone());
            }
        }
    }
}

fn segments(key: &str) -> Vec<&str> {
    let mut segments = Vec::new();
    let mut rest = key;
    // Bound: each pass consumes at least one byte of `rest`.
    while !rest.is_empty() {
        let end = if rest.starts_with('@') {
            rest.match_indices('/')
                .nth(1)
                .map_or(rest.len(), |(i, _)| i)
        } else {
            rest.find('/').unwrap_or(rest.len())
        };
        segments.push(&rest[..end]);
        rest = rest.get(end + 1..).unwrap_or("");
    }
    segments
}

fn strip_trailing_commas(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let (mut in_string, mut escaped) = (false, false);
    for (i, c) in text.char_indices() {
        if in_string {
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_string = false;
            }
        } else if c == '"' {
            in_string = true;
        } else if c == ',' && text[i + 1..].trim_start().starts_with(['}', ']']) {
            continue;
        }
        out.push(c);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{segments, strip_trailing_commas};

    #[test]
    fn reads_bun_lock_keys() {
        assert_eq!(segments("glob"), ["glob"]);
        assert_eq!(segments("@expo/cli/glob"), ["@expo/cli", "glob"]);
        assert_eq!(
            segments("@babel/core/@babel/code-frame"),
            ["@babel/core", "@babel/code-frame"]
        );
        assert_eq!(segments(""), Vec::<&str>::new());
        assert_eq!(
            strip_trailing_commas(r#"{"a": ["x,]", 1,], "b": {"c": 2,},}"#),
            r#"{"a": ["x,]", 1], "b": {"c": 2}}"#
        );
    }
}
