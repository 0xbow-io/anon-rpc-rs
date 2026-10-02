//! The workspace version, written into each package manifest that declares
//! one of its own.

use std::{fs, path::Path};

/// The Cargo workspace's version, which xtask inherits.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Each manifest that carries the version.
pub const MANIFESTS: &[&str] = &[
    "packages/flutter/pubspec.yaml",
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
    "packages/swift/AnonRpc.podspec",
];

/// The npm packages the workspace versions, besides the platform packages.
const NPM_PACKAGES: &[&str] = &[
    "@0xbow-io/anon-rpc-rs-node",
    "@0xbow-io/anon-rpc-rs-react-native",
];

/// The Node add-on's platform packages, which the Node package depends on
/// at exactly the workspace version.
const PLATFORM_PACKAGES: &[&str] = &[
    "@0xbow-io/anon-rpc-rs-node-darwin-arm64",
    "@0xbow-io/anon-rpc-rs-node-darwin-x64",
    "@0xbow-io/anon-rpc-rs-node-linux-x64-gnu",
    "@0xbow-io/anon-rpc-rs-node-linux-arm64-gnu",
    "@0xbow-io/anon-rpc-rs-node-win32-x64-msvc",
];

/// The manifest at `path` with the workspace version in place of its own.
pub fn synced(root: &Path, path: &str) -> Result<String, String> {
    let contents = fs::read_to_string(root.join(path)).map_err(|e| format!("read {path}: {e}"))?;
    rewrite(path, &contents, VERSION)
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
            // A dependency on a platform package.
            let dependency = PLATFORM_PACKAGES
                .iter()
                .find(|name| trimmed.starts_with(&format!("\"{name}\": \"")));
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
    use super::rewrite;

    #[test]
    fn rewrites_only_the_workspace_packages_versions() {
        let lock = r#"{
  "name": "@0xbow-io/anon-rpc-rs-react-native",
  "version": "0.1.0",
  "packages": {
    "": {
      "name": "@0xbow-io/anon-rpc-rs-react-native",
      "version": "0.1.0",
      "dependencies": {}
    },
    "../../impl/browser-harness": {
      "name": "@0xbow-io/anon-rpc-rs-browser-harness",
      "version": "0.3.2"
    }
  }
}
"#;
        let out = rewrite("package-lock.json", lock, "1.2.3").unwrap();
        assert_eq!(out, lock.replace("0.1.0", "1.2.3"));
    }

    #[test]
    fn rewrites_the_platform_packages_and_the_dependencies_on_them() {
        let manifest = r#"{
  "name": "@0xbow-io/anon-rpc-rs-node",
  "version": "0.1.0",
  "optionalDependencies": {
    "@0xbow-io/anon-rpc-rs-node-darwin-arm64": "0.1.0",
    "@0xbow-io/anon-rpc-rs-node-win32-x64-msvc": "0.1.0"
  },
  "devDependencies": {
    "typescript": "^5.6.0"
  }
}
"#;
        let out = rewrite("package.json", manifest, "1.2.3").unwrap();
        assert_eq!(out, manifest.replace("0.1.0", "1.2.3"));
        let platform = "{\n  \"name\": \"@0xbow-io/anon-rpc-rs-node-linux-x64-gnu\",\n  \"version\": \"0.1.0\",\n  \"os\": [\"linux\"]\n}\n";
        assert_eq!(
            rewrite("package.json", platform, "1.2.3").unwrap(),
            platform.replace("0.1.0", "1.2.3")
        );
    }

    #[test]
    fn rewrites_a_pubspec_and_a_podspec() {
        let pubspec = "name: anon_rpc\nversion: 0.1.0\nenvironment:\n  sdk: ^3.13.0\n";
        assert_eq!(
            rewrite("pubspec.yaml", pubspec, "1.2.3").unwrap(),
            pubspec.replace("0.1.0", "1.2.3")
        );
        let podspec =
            "Pod::Spec.new do |s|\n  s.version = \"0.1.0\"\n  s.swift_version = \"6.0\"\nend\n";
        assert_eq!(
            rewrite("AnonRpc.podspec", podspec, "1.2.3").unwrap(),
            podspec.replace("0.1.0", "1.2.3")
        );
    }

    #[test]
    fn a_manifest_without_a_version_is_an_error() {
        assert!(rewrite("pubspec.yaml", "name: anon_rpc\n", "1.2.3").is_err());
    }
}
