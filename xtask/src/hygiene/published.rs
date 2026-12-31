use std::{collections::BTreeSet, path::Path};

use json::Value;

const CHECK: &str = "published-dependencies";

const COROUTINES: &str = "org.jetbrains.kotlinx:kotlinx-coroutines-android";
const HARNESS_CORE: &str = "@0xbow/anon-rpc-rs-harness-core";
const BROWSER_HARNESS: &str = "@0xbow/anon-rpc-rs-browser-harness";

const PUBLISHED: &[(&str, &[&str])] = &[
    ("impl/harness-core/package.json", &[]),
    ("impl/browser-harness/package.json", &[HARNESS_CORE]),
    (
        "impl/browser-extension-harness/package.json",
        &[HARNESS_CORE, BROWSER_HARNESS],
    ),
    ("packages/node/package.json", &[]),
    (
        "packages/react-native/package.json",
        &[BROWSER_HARNESS, "expo", "react-native"],
    ),
    (
        "packages/react-native/android/build.gradle",
        &[
            "com.facebook.react:react-android",
            "io.0xbow:anon-rpc-rs",
            COROUTINES,
        ],
    ),
    ("packages/kotlin/anon-rpc/build.gradle.kts", &[COROUTINES]),
    (
        "packages/flutter/pubspec.yaml",
        &["code_assets", "flutter", "hooks"],
    ),
];

const NPM_NEGATIVE: &str = r#"{
  "dependencies": { "left-pad": "1" },
  "optionalDependencies": { "@0xbow/platform": "1" },
  "peerDependencies": { "react": "*" },
  "devDependencies": { "typescript": "7" }
}"#;

const GRADLE_NEGATIVE: &str = r#"
dependencies {
    implementation("group:kept:1.0")
    api "group:exported:${version}"
    // implementation("group:comment:1.0")
    testImplementation("group:test:1.0")
}
"#;

const PUBSPEC_NEGATIVE: &str = "\
environment:
  sdk: ^3.13.0

dependencies:
  ffi: ^2.0.0
  flutter:
    sdk: flutter

dev_dependencies:
  ffigen: 23.0.0
";

const NEGATIVE: &[(&str, &str, &[&str])] = &[
    ("package.json", NPM_NEGATIVE, &["left-pad", "react"]),
    (
        "build.gradle",
        GRADLE_NEGATIVE,
        &["group:exported", "group:kept"],
    ),
    ("pubspec.yaml", PUBSPEC_NEGATIVE, &["ffi", "flutter"]),
];

pub(crate) fn self_test() -> Result<(), String> {
    for (path, text, expected) in NEGATIVE {
        let found = dependencies(path, text)?;
        if !found.iter().eq(expected.iter()) {
            return Err(format!(
                "{CHECK}-negative: {path} gives {found:?}, not {expected:?}"
            ));
        }
    }
    Ok(())
}

pub(crate) fn check(root: &Path) -> Result<(), String> {
    for (path, allowed) in PUBLISHED {
        let text = std::fs::read_to_string(root.join(path))
            .map_err(|error| format!("{CHECK}: read {path}: {error}"))?;
        let found = dependencies(path, &text)?;
        let allowed = allowed.iter().map(|name| (*name).to_owned()).collect();
        if found != allowed {
            return Err(format!(
                "{CHECK}: {path} depends on {found:?}, not on {allowed:?}. A published package \
                 takes first-party code and its platform only; if this change is meant, update \
                 PUBLISHED in xtask/src/hygiene/published.rs"
            ));
        }
    }
    Ok(())
}

fn dependencies(path: &str, text: &str) -> Result<BTreeSet<String>, String> {
    if path.ends_with("package.json") {
        npm(text).map_err(|error| format!("{CHECK}: parse {path}: {error}"))
    } else if path.ends_with("pubspec.yaml") {
        Ok(pubspec(text))
    } else {
        Ok(gradle(text))
    }
}

fn npm(text: &str) -> Result<BTreeSet<String>, String> {
    let manifest: Value = json::from_str(text).map_err(|error| error.to_string())?;
    let mut names = BTreeSet::new();
    for table in ["dependencies", "optionalDependencies", "peerDependencies"] {
        let Some(entries) = manifest.get(table).and_then(Value::as_object) else {
            continue;
        };
        for (name, _) in entries {
            let platform = table == "optionalDependencies" && name.starts_with("@0xbow/");
            if !platform {
                names.insert(name.clone());
            }
        }
    }
    Ok(names)
}

fn pubspec(text: &str) -> BTreeSet<String> {
    text.lines()
        .skip_while(|line| *line != "dependencies:")
        .skip(1)
        .take_while(|line| line.is_empty() || line.starts_with([' ', '#']))
        .filter_map(|line| line.strip_prefix("  "))
        .filter(|line| !line.starts_with([' ', '#']))
        .filter_map(|line| line.split_once(':'))
        .map(|(name, _)| name.to_owned())
        .collect()
}

fn gradle(text: &str) -> BTreeSet<String> {
    text.lines()
        .map(str::trim_start)
        .filter(|line| {
            ["api", "implementation", "compileOnly", "runtimeOnly"]
                .iter()
                .filter_map(|configuration| line.strip_prefix(configuration))
                .any(|rest| rest.starts_with(['(', ' ']))
        })
        .filter_map(|line| line.split('"').nth(1))
        .map(|coordinates| {
            let mut parts = coordinates.splitn(3, ':');
            let group = parts.next().unwrap_or_default();
            let artifact = parts.next().unwrap_or_default();
            format!("{group}:{artifact}")
        })
        .collect()
}
