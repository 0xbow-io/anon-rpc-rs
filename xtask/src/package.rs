use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use json::Value;

pub const ROOT_CRATE: &str = "anon-rpc";
const SOURCE: &str = "package-set";
const SET_DIR: &str = "package-set";
const BUILD_DIR: &str = "package-set-build";
const CHECKSUM: &str = "{\"files\":{},\"package\":null}";

struct Crate {
    version: String,
    after: BTreeSet<String>,
    links: BTreeSet<String>,
}

pub fn run(root: &Path, allow_dirty: bool) -> Result<(), String> {
    let metadata = metadata(root)?;
    let target = metadata
        .get("target_directory")
        .and_then(Value::as_str)
        .map(PathBuf::from)
        .ok_or("cargo metadata gave no target_directory")?;
    let crates = local_crates(&metadata)?;
    let order = order(&crates)?;
    let set = target.join(SET_DIR);
    let build = target.join(BUILD_DIR);
    for stale in [&set, &build] {
        if stale.exists() {
            fs::remove_dir_all(stale).map_err(|e| format!("remove {}: {e}", stale.display()))?;
        }
    }
    fs::create_dir_all(&set).map_err(|e| format!("create {}: {e}", set.display()))?;
    for name in &order {
        let version = crates.get(name).map_or("", |c| c.version.as_str());
        println!("package: {name} {version}");
        package(root, (&set, &build), name, allow_dirty)?;
        unpack(&build, &set, name, version)?;
    }
    println!(
        "package: {} crates packaged and verified, {ROOT_CRATE} last",
        order.len()
    );
    Ok(())
}

fn metadata(root: &Path) -> Result<Value, String> {
    let output = Command::new(env_cargo())
        .args(["metadata", "--format-version", "1", "--locked"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("run cargo metadata: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let text = String::from_utf8(output.stdout).map_err(|e| format!("cargo metadata: {e}"))?;
    json::from_str(&text).map_err(|e| format!("parse cargo metadata: {e}"))
}

fn env_cargo() -> String {
    std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned())
}

fn text<'a>(value: &'a Value, key: &str) -> Option<&'a str> {
    value.get(key).and_then(Value::as_str)
}

fn local_crates(metadata: &Value) -> Result<BTreeMap<String, Crate>, String> {
    let packages = metadata
        .get("packages")
        .and_then(Value::as_array)
        .ok_or("cargo metadata gave no packages")?;
    let mut crates = BTreeMap::new();
    for package in packages
        .iter()
        .filter(|p| p.get("source").is_some_and(Value::is_null))
    {
        let name = text(package, "name").ok_or("a package has no name")?;
        let version = text(package, "version").ok_or("a package has no version")?;
        let mut after = BTreeSet::new();
        let mut links = BTreeSet::new();
        for dependency in package
            .get("dependencies")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter(|d| d.get("path").is_some())
        {
            let Some(name) = text(dependency, "name") else {
                continue;
            };
            let normal = !matches!(text(dependency, "kind"), Some("dev"));
            if normal {
                links.insert(name.to_owned());
            }
            if normal || text(dependency, "req") != Some("*") {
                after.insert(name.to_owned());
            }
        }
        crates.insert(
            name.to_owned(),
            Crate {
                version: version.to_owned(),
                after,
                links,
            },
        );
    }
    Ok(crates)
}

fn order(crates: &BTreeMap<String, Crate>) -> Result<Vec<String>, String> {
    let mut set = BTreeSet::from([ROOT_CRATE.to_owned()]);
    let mut frontier = vec![ROOT_CRATE.to_owned()];
    for _ in 0..crates.len() {
        let mut next = Vec::new();
        for name in &frontier {
            let links = crates
                .get(name)
                .map(|c| &c.links)
                .ok_or_else(|| format!("{name} is not a local crate"))?;
            next.extend(links.iter().filter(|l| set.insert((*l).clone())).cloned());
        }
        frontier = next;
    }
    let mut order: Vec<String> = Vec::new();
    for _ in 0..set.len() {
        let done: BTreeSet<&str> = order.iter().map(String::as_str).collect();
        let ready: Vec<String> = set
            .iter()
            .filter(|name| !done.contains(name.as_str()))
            .filter(|name| {
                crates.get(*name).is_some_and(|c| {
                    c.after
                        .iter()
                        .all(|a| !set.contains(a) || done.contains(a.as_str()))
                })
            })
            .cloned()
            .collect();
        order.extend(ready);
    }
    if order.len() != set.len() {
        let left: Vec<&String> = set.iter().filter(|n| !order.contains(n)).collect();
        return Err(format!(
            "these crates depend on each other through dependencies that carry a version, so none can be packaged first: {left:?}"
        ));
    }
    Ok(order)
}

fn package(
    root: &Path,
    (set, build): (&Path, &Path),
    name: &str,
    allow_dirty: bool,
) -> Result<(), String> {
    let mut command = Command::new(env_cargo());
    command
        .args(["package", "--locked", "-p", name])
        .arg("--target-dir")
        .arg(build)
        .arg("--config")
        .arg(format!("source.crates-io.replace-with=\"{SOURCE}\""))
        .arg("--config")
        .arg(format!("source.{SOURCE}.directory=\"{}\"", set.display()))
        .current_dir(root);
    if allow_dirty {
        command.arg("--allow-dirty");
    }
    let status = command
        .status()
        .map_err(|e| format!("run cargo package -p {name}: {e}"))?;
    if !status.success() {
        return Err(format!("cargo package -p {name} failed"));
    }
    Ok(())
}

fn unpack(build: &Path, set: &Path, name: &str, version: &str) -> Result<(), String> {
    let file = build
        .join("package")
        .join(format!("{name}-{version}.crate"));
    let status = Command::new("tar")
        .arg("-xzf")
        .arg(&file)
        .arg("-C")
        .arg(set)
        .status()
        .map_err(|e| format!("run tar on {}: {e}", file.display()))?;
    if !status.success() {
        return Err(format!("tar could not unpack {}", file.display()));
    }
    let checksum = set
        .join(format!("{name}-{version}"))
        .join(".cargo-checksum.json");
    fs::write(&checksum, CHECKSUM).map_err(|e| format!("write {}: {e}", checksum.display()))
}
