//! The newest release of a crate on crates.io or a package on npm, and what
//! it requires.

use std::env;

use semver::Version;
use serde_json::Value;

use super::run_ok;

/// The newest release of `package`, and its requirements on `dependency`,
/// from the crates.io sparse index when `crates` is set and the npm
/// registry otherwise. The newest crate is the highest version neither
/// yanked nor a pre-release; the newest npm package is the `latest` tag.
pub fn newest(
    crates: bool,
    package: &str,
    dependency: &str,
) -> Result<(String, Vec<String>), String> {
    let (release, requires) = if crates {
        crate_release(package)?
    } else {
        npm_release(package)?
    };
    let mut reqs: Vec<String> = requires
        .into_iter()
        .filter(|(name, _)| name == dependency)
        .map(|(_, req)| req)
        .collect();
    reqs.sort();
    reqs.dedup();
    Ok((release, reqs))
}

fn get(url: &str, accept: &str) -> Result<String, String> {
    run_ok(
        &env::temp_dir(),
        "curl",
        &[
            "-fsSL",
            "--retry",
            "3",
            "-H",
            &format!("Accept: {accept}"),
            url,
        ],
    )
}

type Release = (String, Vec<(String, String)>);

fn crate_release(name: &str) -> Result<Release, String> {
    let lower = name.to_lowercase();
    let path = match lower.len() {
        1 | 2 => format!("{}/{lower}", lower.len()),
        3 => format!("3/{}/{lower}", &lower[..1]),
        _ => format!("{}/{}/{lower}", &lower[..2], &lower[2..4]),
    };
    let index = get(&format!("https://index.crates.io/{path}"), "text/plain")?;
    let mut newest: Option<(Version, Value)> = None;
    for line in index.lines() {
        let entry: Value =
            serde_json::from_str(line).map_err(|e| format!("parse the index of {name}: {e}"))?;
        let Some(version) = entry["vers"].as_str().and_then(|v| Version::parse(v).ok()) else {
            continue;
        };
        if entry["yanked"] == true || !version.pre.is_empty() {
            continue;
        }
        if newest.as_ref().is_none_or(|(v, _)| version > *v) {
            newest = Some((version, entry));
        }
    }
    let (version, entry) = newest.ok_or(format!("crates.io has no release of {name}"))?;
    let requires = entry["deps"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|dep| dep["kind"] != "dev")
        .filter_map(|dep| {
            let name = dep["package"].as_str().or(dep["name"].as_str())?;
            Some((name.to_owned(), dep["req"].as_str()?.to_owned()))
        })
        .collect();
    Ok((version.to_string(), requires))
}

fn npm_release(name: &str) -> Result<Release, String> {
    let url = format!("https://registry.npmjs.org/{}", name.replace('/', "%2f"));
    let document: Value = serde_json::from_str(&get(&url, "application/vnd.npm.install-v1+json")?)
        .map_err(|e| format!("parse the npm metadata of {name}: {e}"))?;
    let latest = document["dist-tags"]["latest"]
        .as_str()
        .ok_or(format!("npm has no latest release of {name}"))?;
    let manifest = &document["versions"][latest];
    let requires = ["dependencies", "optionalDependencies", "peerDependencies"]
        .iter()
        .flat_map(|key| manifest[*key].as_object().into_iter().flatten())
        .filter_map(|(name, req)| Some((name.clone(), req.as_str()?.to_owned())))
        .collect();
    Ok((latest.to_owned(), requires))
}
