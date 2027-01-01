use std::{fs, path::Path};

use crate::toml;

pub const ROOT_MANIFEST: &str = "Cargo.toml";

pub const MANIFESTS: &[&str] = &[
    "impl/harness-core/package.json",
    "impl/browser-harness/package.json",
    "impl/browser-extension-harness/package.json",
    "impl/bun.lock",
    "packages/flutter/pubspec.yaml",
    "packages/flutter/darwin/anon_rpc_rs.podspec",
    "packages/flutter/example/pubspec.lock",
    "packages/flutter_http/pubspec.yaml",
    "packages/flutter_http/pubspec.lock",
    "packages/node/package.json",
    "packages/node/bun.lock",
    "packages/node/npm/darwin-arm64/package.json",
    "packages/node/npm/darwin-x64/package.json",
    "packages/node/npm/linux-x64-gnu/package.json",
    "packages/node/npm/linux-arm64-gnu/package.json",
    "packages/node/npm/win32-x64-msvc/package.json",
    "packages/react-native/package.json",
    "packages/react-native/bun.lock",
    "packages/react-native/example/bun.lock",
    "packages/react-native/example-legacy/bun.lock",
    "packages/swift/AnonRpc.podspec",
];

pub const CARGO_FILES: &[&str] = &[
    "crates/anon-rpc/Cargo.toml",
    "crates/anon-rpc-nox-native/Cargo.toml",
    "crates/anon-rpc-nym-native/Cargo.toml",
    "crates/anon-rpc-tor-native/Cargo.toml",
    "crates/anon-rpc-alloy/Cargo.lock",
    "crates/anon-rpc-alloy/Cargo.toml",
    "crates/anon-rpc-nox/fuzz/Cargo.lock",
    "crates/anon-rpc-nym/fuzz/Cargo.lock",
    "crates/anon-rpc-nym/oracle/Cargo.lock",
    "crates/anon-rpc-specifier/bench/Cargo.lock",
    "crates/anon-rpc-specifier/fuzz/Cargo.lock",
    "crates/anon-rpc-tor-native/compare/Cargo.lock",
    "crates/anon-rpc-tor-sim/arti/Cargo.lock",
    "crates/anon-rpc-tor-sim/bench/Cargo.lock",
    "crates/anon-rpc-tor-wasm/fuzz/Cargo.lock",
    "crates/anon-rpc-tor-wasm/interop/Cargo.lock",
    "crates/anon-rpc-tor-wasm/roots/oracle/Cargo.lock",
    "crates/anon-rpc-tor/bench/Cargo.lock",
    "crates/anon-rpc-tor/fuzz/Cargo.lock",
    "crates/anon-rpc-tower/Cargo.lock",
    "crates/anon-rpc-tower/Cargo.toml",
    "crates/anon-rpc-wire/bench/Cargo.lock",
    "crates/anon-rpc-wire/fuzz/Cargo.lock",
    "crates/anon-rpc/bench/Cargo.lock",
    "crates/anon-rpc/interop/Cargo.lock",
];

pub const DOCS: &[&str] = &[
    "README.md",
    "crates/anon-rpc/README.md",
    "crates/anon-rpc-specifier/README.md",
    "docs/integrate-network.md",
    "docs/integrate-wallet.md",
    "impl/browser-harness/README.md",
    "impl/browser-extension-harness/README.md",
    "packages/flutter/README.md",
    "packages/flutter_http/README.md",
    "packages/kotlin/README.md",
    "packages/node/README.md",
    "packages/react-native/README.md",
    "packages/swift/README.md",
];

const PACKAGED_DEPENDENTS: &[&str] = &[
    "crates/anon-rpc/Cargo.toml",
    "crates/anon-rpc-nox-native/Cargo.toml",
    "crates/anon-rpc-nym-native/Cargo.toml",
    "crates/anon-rpc-tor-native/Cargo.toml",
];

const RELEASE_CRATES: &[&str] = &[
    "anon-rpc",
    "anon-rpc-alloy",
    "anon-rpc-c-abi",
    "anon-rpc-catalog",
    "anon-rpc-node",
    "anon-rpc-nox",
    "anon-rpc-nox-native",
    "anon-rpc-nox-sim",
    "anon-rpc-nym",
    "anon-rpc-nym-native",
    "anon-rpc-nym-sim",
    "anon-rpc-specifier",
    "anon-rpc-tor",
    "anon-rpc-tor-native",
    "anon-rpc-tor-sim",
    "anon-rpc-tor-wasm",
    "anon-rpc-tower",
    "anon-rpc-wire",
];

const NPM_PACKAGES: &[&str] = &[
    "@0xbow/anon-rpc-rs-harness-core",
    "@0xbow/anon-rpc-rs-browser-harness",
    "@0xbow/anon-rpc-rs-browser-extension-harness",
    "@0xbow/anon-rpc-rs-node",
    "@0xbow/anon-rpc-rs-react-native",
];

const PLATFORM_PACKAGES: &[&str] = &[
    "@0xbow/anon-rpc-rs-node-darwin-arm64",
    "@0xbow/anon-rpc-rs-node-darwin-x64",
    "@0xbow/anon-rpc-rs-node-linux-x64-gnu",
    "@0xbow/anon-rpc-rs-node-linux-arm64-gnu",
    "@0xbow/anon-rpc-rs-node-win32-x64-msvc",
];

const DART_PACKAGE: &str = "anon_rpc_rs";

pub fn release(root: &Path) -> Result<String, String> {
    let text = fs::read_to_string(root.join(ROOT_MANIFEST))
        .map_err(|e| format!("read {ROOT_MANIFEST}: {e}"))?;
    let manifest = toml::parse(&text).map_err(|e| format!("parse {ROOT_MANIFEST}: {e}"))?;
    manifest
        .get("workspace")
        .and_then(|workspace| workspace.get("package"))
        .and_then(|package| package.get("version"))
        .and_then(toml::Value::as_str)
        .map(str::to_owned)
        .ok_or_else(|| format!("{ROOT_MANIFEST} sets no workspace.package.version"))
}

pub fn synced(root: &Path, path: &str, version: &str) -> Result<String, String> {
    let contents = fs::read_to_string(root.join(path)).map_err(|e| format!("read {path}: {e}"))?;
    rewrite_file(path, &contents, version)
}

fn rewrite_file(path: &str, contents: &str, version: &str) -> Result<String, String> {
    if path.ends_with("Cargo.toml") || path.ends_with("Cargo.lock") {
        return rewrite_cargo(path, contents, version);
    }
    rewrite(path, contents, version)
}

pub fn doc_synced(root: &Path, path: &str, version: &str) -> Result<String, String> {
    let contents = fs::read_to_string(root.join(path)).map_err(|e| format!("read {path}: {e}"))?;
    rewrite_doc(path, &contents, version)
}

fn rewrite_cargo(path: &str, contents: &str, version: &str) -> Result<String, String> {
    let lockfile = path.ends_with("Cargo.lock");
    let mut out = String::with_capacity(contents.len());
    let mut in_package = false;
    let mut replaced = 0;
    for line in contents.split_inclusive('\n') {
        let ending = if line.ends_with('\n') { "\n" } else { "" };
        let trimmed = line.trim_end();
        if trimmed.starts_with('[') {
            in_package = !lockfile && trimmed == "[package]";
        } else if lockfile && trimmed.starts_with("name = ") {
            in_package = RELEASE_CRATES
                .iter()
                .any(|name| trimmed == format!("name = \"{name}\""));
        }
        if in_package && trimmed.starts_with("version = \"") {
            out.push_str("version = \"");
            out.push_str(version);
            out.push('"');
            out.push_str(ending);
            replaced += 1;
            in_package = false;
        } else if let Some(synced) = PACKAGED_DEPENDENTS
            .contains(&path)
            .then(|| dependency_synced(trimmed, version))
            .flatten()
        {
            out.push_str(&synced);
            out.push_str(ending);
            replaced += 1;
        } else {
            out.push_str(line);
        }
    }
    if replaced == 0 {
        return Err(format!("{path} declares no version"));
    }
    Ok(out)
}

fn dependency_synced(line: &str, version: &str) -> Option<String> {
    let (name, table) = line.split_once(" = {")?;
    if !RELEASE_CRATES.contains(&name) {
        return None;
    }
    let (before, rest) = table.split_once("version = \"")?;
    let (_, after) = rest.split_once('"')?;
    Some(format!("{name} = {{{before}version = \"{version}\"{after}"))
}

fn rewrite_doc(path: &str, contents: &str, version: &str) -> Result<String, String> {
    let mut out = String::with_capacity(contents.len());
    let mut replaced = 0;
    for line in contents.split_inclusive('\n') {
        if !line.contains("anon-rpc-rs") {
            out.push_str(line);
            continue;
        }
        let bytes = line.as_bytes();
        let mut copied = 0;
        let mut i = 1;
        // Bound: each pass advances `i` by at least one byte of the line.
        while let Some(rest) = bytes.get(i..).filter(|rest| !rest.is_empty()) {
            let before = bytes.get(i - 1).copied().unwrap_or_default();
            let word_before = i.checked_sub(2).and_then(|at| bytes.get(at));
            let after_v = before == b'v' && word_before.is_none_or(|b| !b.is_ascii_alphanumeric());
            let follows = after_v || matches!(before, b'-' | b':');
            match version_len(rest).filter(|_| follows) {
                Some(len) => {
                    out.push_str(&line[copied..i]);
                    out.push_str(version);
                    replaced += 1;
                    i += len;
                    copied = i;
                }
                None => i += 1,
            }
        }
        out.push_str(&line[copied..]);
    }
    if replaced == 0 {
        return Err(format!("{path} names no release"));
    }
    Ok(out)
}

fn version_len(s: &[u8]) -> Option<usize> {
    let digits = |from: usize| {
        let rest = s.get(from..).unwrap_or_default();
        rest.iter().take_while(|b| b.is_ascii_digit()).count()
    };
    let mut end = 0;
    for part in 0..3 {
        if part > 0 {
            if s.get(end) != Some(&b'.') {
                return None;
            }
            end += 1;
        }
        let len = digits(end);
        if len == 0 {
            return None;
        }
        end += len;
    }
    let ends = |at: usize| match s.get(at) {
        Some(b'.') => !s.get(at + 1).is_some_and(u8::is_ascii_digit),
        Some(b) => !b.is_ascii_alphanumeric(),
        None => true,
    };
    if s.get(end) == Some(&b'-') {
        let mut pre = end + 1;
        let letters = s
            .get(pre..)
            .unwrap_or_default()
            .iter()
            .take_while(|b| b.is_ascii_lowercase())
            .count();
        if letters > 0 {
            pre += letters;
            // Bound: each pass advances `pre` past a dot and at least one digit.
            while s.get(pre) == Some(&b'.') && digits(pre + 1) > 0 {
                pre += 1 + digits(pre + 1);
            }
            if ends(pre) {
                return Some(pre);
            }
        }
    }
    ends(end).then_some(end)
}

fn exact_dependencies_synced(line: &str, version: &str) -> Option<String> {
    let mut synced = None;
    for name in NPM_PACKAGES.iter().chain(PLATFORM_PACKAGES) {
        let key = format!("\"{name}\": \"");
        let current = synced.as_deref().unwrap_or(line);
        let Some((before, rest)) = current.split_once(&key) else {
            continue;
        };
        let Some((spec, after)) = rest.split_once('"') else {
            continue;
        };
        if spec.starts_with(|c: char| c.is_ascii_digit()) {
            synced = Some(format!("{before}{key}{version}\"{after}"));
        }
    }
    synced
}

fn rewrite(path: &str, contents: &str, version: &str) -> Result<String, String> {
    let mut out = String::with_capacity(contents.len());
    let mut names_package = false;
    let mut replaced = 0;
    for line in contents.split_inclusive('\n') {
        let trimmed = line.trim_start();
        let indent = &line[..line.len() - trimmed.len()];
        let ending = if line.ends_with('\n') { "\n" } else { "" };
        let extension = Path::new(path).extension().and_then(|ext| ext.to_str());
        let rewritten = if extension == Some("json") || path.ends_with("bun.lock") {
            let follows = names_package && trimmed.starts_with("\"version\": ");
            names_package = NPM_PACKAGES
                .iter()
                .chain(PLATFORM_PACKAGES)
                .any(|name| trimmed.starts_with(&format!("\"name\": \"{name}\"")));
            let comma = if trimmed.trim_end().ends_with(',') {
                ","
            } else {
                ""
            };
            if follows {
                Some(format!("{indent}\"version\": \"{version}\"{comma}{ending}"))
            } else {
                exact_dependencies_synced(line, version)
            }
        } else if path.ends_with("pubspec.lock") {
            if indent == "  " {
                names_package = trimmed.trim_end() == format!("{DART_PACKAGE}:");
            }
            (names_package && indent == "    " && trimmed.starts_with("version: "))
                .then(|| format!("{indent}version: \"{version}\"{ending}"))
        } else if extension == Some("yaml") {
            trimmed
                .starts_with("version: ")
                .then(|| format!("version: {version}{ending}"))
                .filter(|_| indent.is_empty())
        } else {
            trimmed
                .starts_with("s.version = ")
                .then(|| format!("{indent}s.version = \"{version}\"{ending}"))
        };
        match rewritten {
            Some(line) => {
                out.push_str(&line);
                replaced += 1;
            }
            None => out.push_str(line),
        }
    }
    if replaced == 0 {
        return Err(format!("{path} declares no version"));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use json::Value;

    use super::{rewrite_doc, rewrite_file};

    #[test]
    fn rewrites() {
        let vectors: Value = json::from_str(include_str!("../vectors/version.json")).unwrap();
        let cases = vectors["rewrite"].as_array().unwrap();
        assert!(!cases.is_empty(), "version.json has no cases");
        for case in cases {
            let text = |key: &str| case[key].as_str().unwrap();
            let name = text("name");
            let (path, input, version) = (text("path"), text("input"), text("version"));
            let out = if case["doc"] == true {
                rewrite_doc(path, input, version)
            } else {
                rewrite_file(path, input, version)
            };
            match case["output"].as_str() {
                Some(expected) => assert_eq!(out.as_deref(), Ok(expected), "{name}"),
                None => assert!(out.is_err(), "{name}"),
            }
        }
    }
}
