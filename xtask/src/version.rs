//! The workspace version, written into each package manifest that declares
//! one of its own.

use std::{fs, path::Path};

/// The Cargo workspace's version, which xtask inherits.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Each manifest that carries the version.
pub const MANIFESTS: &[&str] = &[
    "impl/harness-core/package.json",
    "impl/browser-harness/package.json",
    "impl/browser-extension-harness/package.json",
    "impl/package-lock.json",
    "packages/flutter/pubspec.yaml",
    "packages/flutter/example/pubspec.lock",
    "packages/node/package.json",
    "packages/node/package-lock.json",
    "packages/node/npm/darwin-arm64/package.json",
    "packages/node/npm/darwin-x64/package.json",
    "packages/node/npm/linux-x64-gnu/package.json",
    "packages/node/npm/linux-arm64-gnu/package.json",
    "packages/node/npm/win32-x64-msvc/package.json",
    "packages/react-native/package.json",
    "packages/react-native/package-lock.json",
    "packages/react-native/example/package-lock.json",
    "packages/react-native/example-legacy/package-lock.json",
    "packages/swift/AnonRpc.podspec",
];

/// Each document whose install steps name the release.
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

/// The npm packages the workspace versions, besides the platform packages.
const NPM_PACKAGES: &[&str] = &[
    "@0xbow/anon-rpc-rs-harness-core",
    "@0xbow/anon-rpc-rs-browser-harness",
    "@0xbow/anon-rpc-rs-browser-extension-harness",
    "@0xbow/anon-rpc-rs-node",
    "@0xbow/anon-rpc-rs-react-native",
];

/// The Node add-on's platform packages.
const PLATFORM_PACKAGES: &[&str] = &[
    "@0xbow/anon-rpc-rs-node-darwin-arm64",
    "@0xbow/anon-rpc-rs-node-darwin-x64",
    "@0xbow/anon-rpc-rs-node-linux-x64-gnu",
    "@0xbow/anon-rpc-rs-node-linux-arm64-gnu",
    "@0xbow/anon-rpc-rs-node-win32-x64-msvc",
];

/// The Dart package the workspace versions.
const DART_PACKAGE: &str = "anon_rpc_rs";

/// The manifest at `path` with the workspace version in place of its own.
pub fn synced(root: &Path, path: &str) -> Result<String, String> {
    let contents = fs::read_to_string(root.join(path)).map_err(|e| format!("read {path}: {e}"))?;
    rewrite(path, &contents, VERSION)
}

/// The document at `path` with the workspace version in each of its
/// references to the release.
pub fn doc_synced(root: &Path, path: &str) -> Result<String, String> {
    let contents = fs::read_to_string(root.join(path)).map_err(|e| format!("read {path}: {e}"))?;
    rewrite_doc(path, &contents, VERSION)
}

/// `contents`, the document at `path`, with `version` in place of each
/// version that follows `v`, `-` or `:` on a line naming anon-rpc-rs: a
/// release tag, an asset's file name or a Maven coordinate.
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
        while i < bytes.len() {
            let after_v = bytes[i - 1] == b'v' && (i < 2 || !bytes[i - 2].is_ascii_alphanumeric());
            let follows = after_v || matches!(bytes[i - 1], b'-' | b':');
            match version_len(&bytes[i..]).filter(|_| follows) {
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

/// The length of the version `s` starts with: `major.minor.patch`, with a
/// pre-release part such as `-alpha.1` when one follows.
fn version_len(s: &[u8]) -> Option<usize> {
    let digits = |from: usize| s[from..].iter().take_while(|b| b.is_ascii_digit()).count();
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
        let letters = s[pre..]
            .iter()
            .take_while(|b| b.is_ascii_lowercase())
            .count();
        if letters > 0 {
            pre += letters;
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

/// `contents`, the manifest at `path`, declaring `version`.
fn rewrite(path: &str, contents: &str, version: &str) -> Result<String, String> {
    let mut out = String::with_capacity(contents.len());
    let mut names_package = false;
    let mut replaced = 0;
    for line in contents.split_inclusive('\n') {
        let trimmed = line.trim_start();
        let indent = &line[..line.len() - trimmed.len()];
        let ending = if line.ends_with('\n') { "\n" } else { "" };
        let rewritten = if path.ends_with(".json") {
            // A version that follows the name of one of the workspace's npm
            // packages: a package.json, or its entry in a lockfile.
            let follows = names_package && trimmed.starts_with("\"version\": ");
            names_package = NPM_PACKAGES
                .iter()
                .chain(PLATFORM_PACKAGES)
                .any(|name| trimmed.starts_with(&format!("\"name\": \"{name}\"")));
            // A dependency on one of them at an exact version. A `file:`
            // dependency, or one on any version, already accepts it.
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
            // The version of the package's entry in a lockfile.
            if indent == "  " {
                names_package = trimmed.trim_end() == format!("{DART_PACKAGE}:");
            }
            (names_package && indent == "    " && trimmed.starts_with("version: "))
                .then(|| format!("{indent}version: \"{version}\"{ending}"))
        } else if path.ends_with(".yaml") {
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
    use super::{rewrite, rewrite_doc};

    #[test]
    fn rewrites_only_the_workspace_packages_versions() {
        let lock = r#"{
  "name": "@0xbow/anon-rpc-rs-react-native",
  "version": "0.1.0",
  "packages": {
    "": {
      "name": "@0xbow/anon-rpc-rs-react-native",
      "version": "0.1.0",
      "dependencies": {
        "@0xbow/anon-rpc-rs-browser-harness": "file:../../impl/browser-harness"
      }
    },
    "../../impl/browser-harness": {
      "name": "@0xbow/anon-rpc-rs-browser-harness",
      "version": "0.1.0",
      "dependencies": {
        "@kpstreams/webrtc-client": "^0.2.1"
      }
    },
    "node_modules/@kpstreams/webrtc-client": {
      "version": "0.2.1"
    }
  }
}
"#;
        let out = rewrite("package-lock.json", lock, "1.2.3").unwrap();
        assert_eq!(out, lock.replace("0.1.0", "1.2.3"));
    }

    #[test]
    fn rewrites_an_exact_dependency_on_a_harness_and_keeps_a_range() {
        let manifest = r#"{
  "name": "@0xbow/anon-rpc-rs-browser-extension-harness",
  "version": "0.1.0",
  "dependencies": {
    "@0xbow/anon-rpc-rs-browser-harness": "0.1.0"
  }
}
"#;
        let out = rewrite("package.json", manifest, "1.2.3").unwrap();
        assert_eq!(out, manifest.replace("0.1.0", "1.2.3"));
        let site = "{\n  \"name\": \"anon-rpc-site\",\n  \"version\": \"0.0.0\",\n  \"dependencies\": {\n    \"@0xbow/anon-rpc-rs-browser-harness\": \"*\"\n  }\n}\n";
        assert!(rewrite("package.json", site, "1.2.3").is_err());
    }

    #[test]
    fn rewrites_the_platform_packages_and_the_dependencies_on_them() {
        let manifest = r#"{
  "name": "@0xbow/anon-rpc-rs-node",
  "version": "0.1.0",
  "optionalDependencies": {
    "@0xbow/anon-rpc-rs-node-darwin-arm64": "0.1.0",
    "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "0.1.0"
  },
  "devDependencies": {
    "typescript": "^5.6.0"
  }
}
"#;
        let out = rewrite("package.json", manifest, "1.2.3").unwrap();
        assert_eq!(out, manifest.replace("0.1.0", "1.2.3"));
        let platform = "{\n  \"name\": \"@0xbow/anon-rpc-rs-node-linux-x64-gnu\",\n  \"version\": \"0.1.0\",\n  \"os\": [\"linux\"]\n}\n";
        assert_eq!(
            rewrite("package.json", platform, "1.2.3").unwrap(),
            platform.replace("0.1.0", "1.2.3")
        );
    }

    #[test]
    fn rewrites_a_pubspec_its_lockfile_and_a_podspec() {
        let pubspec = "name: anon_rpc_rs\nversion: 0.1.0\nenvironment:\n  sdk: ^3.13.0\n";
        assert_eq!(
            rewrite("pubspec.yaml", pubspec, "1.2.3").unwrap(),
            pubspec.replace("0.1.0", "1.2.3")
        );
        let lock = "packages:\n  anon_rpc_rs:\n    source: path\n    version: \"0.1.0\"\n  args:\n    source: hosted\n    version: \"2.7.0\"\n";
        assert_eq!(
            rewrite("pubspec.lock", lock, "1.2.3").unwrap(),
            lock.replace("0.1.0", "1.2.3")
        );
        let podspec =
            "Pod::Spec.new do |s|\n  s.version = \"0.1.0\"\n  s.swift_version = \"6.0\"\nend\n";
        assert_eq!(
            rewrite("AnonRpc.podspec", podspec, "1.2.3").unwrap(),
            podspec.replace("0.1.0", "1.2.3")
        );
    }

    #[test]
    fn rewrites_a_documents_release_references_and_nothing_else() {
        let doc = r#"Requires Node 24.21.0 and glibc 2.28.

```sh
gh release download v0.3.9 --repo 0xbow-io/anon-rpc-rs --pattern 'anon-rpc-rs-specifier-0.3.9-x86_64-pc-windows-msvc.zip'
gh release download v0.3.9-rc.2 --repo 0xbow-io/anon-rpc-rs --pattern '0xbow-anon-rpc-rs-node-darwin-arm64-0.3.9-rc.2.tgz'
```

anon-rpc = { git = "https://github.com/0xbow-io/anon-rpc-rs", tag = "v0.3.9" }
    implementation("io.0xbow:anon-rpc-rs:0.3.9")
    "@0xbow/anon-rpc-rs-browser-harness": "^0.3.9", "anon-rpc-rs-flutter-0.3.9.1"
"#;
        let expected = r#"Requires Node 24.21.0 and glibc 2.28.

```sh
gh release download v1.2.3-alpha.1 --repo 0xbow-io/anon-rpc-rs --pattern 'anon-rpc-rs-specifier-1.2.3-alpha.1-x86_64-pc-windows-msvc.zip'
gh release download v1.2.3-alpha.1 --repo 0xbow-io/anon-rpc-rs --pattern '0xbow-anon-rpc-rs-node-darwin-arm64-1.2.3-alpha.1.tgz'
```

anon-rpc = { git = "https://github.com/0xbow-io/anon-rpc-rs", tag = "v1.2.3-alpha.1" }
    implementation("io.0xbow:anon-rpc-rs:1.2.3-alpha.1")
    "@0xbow/anon-rpc-rs-browser-harness": "^0.3.9", "anon-rpc-rs-flutter-0.3.9.1"
"#;
        assert_eq!(
            rewrite_doc("README.md", doc, "1.2.3-alpha.1").unwrap(),
            expected
        );
        assert!(rewrite_doc("README.md", "Node 24.21.0\n", "1.2.3").is_err());
    }

    #[test]
    fn a_manifest_without_a_version_is_an_error() {
        assert!(rewrite("pubspec.yaml", "name: anon_rpc_rs\n", "1.2.3").is_err());
    }
}
