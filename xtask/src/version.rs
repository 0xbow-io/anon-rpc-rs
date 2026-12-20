use std::{fs, path::Path};

pub const VERSION: &str = env!("CARGO_PKG_VERSION");

pub const MANIFESTS: &[&str] = &[
    "impl/harness-core/package.json",
    "impl/browser-harness/package.json",
    "impl/browser-extension-harness/package.json",
    "impl/bun.lock",
    "packages/flutter/pubspec.yaml",
    "packages/flutter/example/pubspec.lock",
    "packages/node/package.json",
    "packages/node/bun.lock",
    "packages/node/npm/darwin-arm64/package.json",
    "packages/node/npm/darwin-x64/package.json",
    "packages/node/npm/linux-x64-gnu/package.json",
    "packages/node/npm/linux-arm64-gnu/package.json",
    "packages/node/npm/win32-x64-msvc/package.json",
    "packages/react-native/package.json",
    "packages/swift/AnonRpc.podspec",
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
    "packages/kotlin/README.md",
    "packages/node/README.md",
    "packages/react-native/README.md",
    "packages/swift/README.md",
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

pub fn synced(root: &Path, path: &str) -> Result<String, String> {
    let contents = fs::read_to_string(root.join(path)).map_err(|e| format!("read {path}: {e}"))?;
    rewrite(path, &contents, VERSION)
}

pub fn doc_synced(root: &Path, path: &str) -> Result<String, String> {
    let contents = fs::read_to_string(root.join(path)).map_err(|e| format!("read {path}: {e}"))?;
    rewrite_doc(path, &contents, VERSION)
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
            let dependency = NPM_PACKAGES.iter().chain(PLATFORM_PACKAGES).find(|name| {
                trimmed
                    .strip_prefix(&format!("\"{name}\": \""))
                    .is_some_and(|spec| spec.starts_with(|c: char| c.is_ascii_digit()))
            });
            let comma = if trimmed.trim_end().ends_with(',') {
                ","
            } else {
                ""
            };
            match dependency {
                Some(name) => Some(format!("{indent}\"{name}\": \"{version}\"{comma}{ending}")),
                None => {
                    follows.then(|| format!("{indent}\"version\": \"{version}\"{comma}{ending}"))
                }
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
    use serde_json::Value;

    use super::{rewrite, rewrite_doc};

    #[test]
    fn rewrites() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/version.json")).unwrap();
        let cases = vectors["rewrite"].as_array().unwrap();
        assert!(!cases.is_empty(), "version.json has no cases");
        for case in cases {
            let text = |key: &str| case[key].as_str().unwrap();
            let name = text("name");
            let (path, input, version) = (text("path"), text("input"), text("version"));
            let out = if case["doc"] == true {
                rewrite_doc(path, input, version)
            } else {
                rewrite(path, input, version)
            };
            match case["output"].as_str() {
                Some(expected) => assert_eq!(out.as_deref(), Ok(expected), "{name}"),
                None => assert!(out.is_err(), "{name}"),
            }
        }
    }
}
