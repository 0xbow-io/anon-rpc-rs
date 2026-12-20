use proc_macro2::{Delimiter, TokenStream, TokenTree};

use super::{Finding, scope, tree::Tree};

const TABLE: &str = "lint-table";
const ROOT: &str = "lint-root";
const BROAD: &str = "lint-broad";
const CONFIG: &str = "lint-config";

const WORKSPACE_MANIFEST: &str = "Cargo.toml";
const CARGO_CONFIG: &str = ".cargo/config.toml";
const CONFIG_KEYS: &[&str] = &[
    "rustflags",
    "rustdocflags",
    "linker",
    "runner",
    "rustc",
    "rustdoc",
    "rustc-wrapper",
    "rustc-workspace-wrapper",
];
const ROOTS: &[&str] = &["src/lib.rs", "src/main.rs"];

type Level = (&'static str, &'static str, &'static [&'static str]);

const TABLE_LEVELS: &[Level] = &[
    ("clippy", "all", &["warn", "deny"]),
    ("clippy", "pedantic", &["warn", "deny"]),
    ("clippy", "allow_attributes", &["warn", "deny"]),
    (
        "clippy",
        "allow_attributes_without_reason",
        &["warn", "deny"],
    ),
    ("rust", "unsafe_code", &["deny", "forbid"]),
];

const ROOT_DENIES: &[&str] = &[
    "clippy::expect_used",
    "clippy::indexing_slicing",
    "clippy::panic",
    "clippy::unreachable",
    "clippy::unwrap_used",
];

const BROAD_ALLOWS: &[&str] = &["warnings", "clippy::all", "clippy::pedantic", "unsafe_code"];

const NEGATIVE_MANIFEST: &str = r#"[package]
name = "negative"

[lints.rust]
unsafe_code = "allow"

[lints.clippy]
all = { level = "deny", priority = -1 }
allow_attributes = "deny"
"#;

const NEGATIVE_MANIFEST_EXPECTED: &[&str] =
    &["pedantic", "allow_attributes_without_reason", "unsafe_code"];

const NEGATIVE_ROOT: &str = r"#![cfg_attr(not(test), deny(clippy::unwrap_used, clippy::panic))]
#![cfg_attr(test, deny(clippy::expect_used))]
#![deny(clippy::indexing_slicing)]
";

const NEGATIVE_ROOT_EXPECTED: &[&str] = &["clippy::expect_used", "clippy::unreachable"];

const NEGATIVE_BROAD: &str = r#"
#![deny(warnings)]
#[expect(unsafe_code, reason = "a reason")]
mod narrow {}
#[cfg_attr(test, allow(clippy::pedantic))]
fn tested() {}
const TEXT: &str = "allow(warnings)";
fn inner() { #[allow(unused, clippy::all)] let unused = 1; }
"#;

const NEGATIVE_BROAD_EXPECTED: &[usize] = &[2, 5, 8];

const NEGATIVE_CONFIG: &str = r#"[alias]
xtask = "run --package xtask --"

[build]
rustflags = ["-A", "warnings"]

[target.x86_64-unknown-linux-gnu]
runner = "wrapper"
"#;

const NEGATIVE_CONFIG_EXPECTED: &[&str] =
    &["build.rustflags", "target.x86_64-unknown-linux-gnu.runner"];

pub(crate) fn self_test() -> Result<(), String> {
    let found = missing_levels(NEGATIVE_MANIFEST, None)?
        .into_iter()
        .map(|(_, name, _)| name)
        .collect::<Vec<_>>();
    if found != NEGATIVE_MANIFEST_EXPECTED {
        return Err(format!(
            "{TABLE}-negative: the scan found {found:?} in its negative case, not \
             {NEGATIVE_MANIFEST_EXPECTED:?}"
        ));
    }
    let found = missing_denies(NEGATIVE_ROOT)?;
    if found != NEGATIVE_ROOT_EXPECTED {
        return Err(format!(
            "{ROOT}-negative: the scan found {found:?} in its negative case, not \
             {NEGATIVE_ROOT_EXPECTED:?}"
        ));
    }
    let found = config_keys(NEGATIVE_CONFIG)?;
    if found != NEGATIVE_CONFIG_EXPECTED {
        return Err(format!(
            "{CONFIG}-negative: the scan found {found:?} in its negative case, not \
             {NEGATIVE_CONFIG_EXPECTED:?}"
        ));
    }
    let found = broad_lines(NEGATIVE_BROAD)?;
    if found != NEGATIVE_BROAD_EXPECTED {
        return Err(format!(
            "{BROAD}-negative: the scan found lines {found:?} in its negative case, not \
             {NEGATIVE_BROAD_EXPECTED:?}"
        ));
    }
    Ok(())
}

pub(crate) fn check(tree: &Tree) -> Result<Vec<Finding>, String> {
    let workspace = tree.manifests.get(WORKSPACE_MANIFEST).map(String::as_str);
    let mut findings = Vec::new();
    for directory in scope::SHIPPED_CRATES.iter().chain(scope::TOOL_CRATES) {
        let path = format!("{directory}/Cargo.toml");
        let text = tree
            .manifests
            .get(&path)
            .ok_or_else(|| format!("{TABLE}: {path} is not tracked"))?;
        let line = text
            .lines()
            .position(|line| line.trim() == "[package]")
            .map_or(1, |index| index + 1);
        for (group, name, levels) in missing_levels(text, workspace)? {
            findings.push(Finding {
                check: TABLE,
                path: path.clone(),
                line,
                detail: format!("[lints.{group}] sets no {name} of {}", levels.join(" or ")),
            });
        }
        findings.extend(roots(tree, directory)?);
    }
    if let Some(text) = tree.manifests.get(CARGO_CONFIG) {
        findings.extend(config_keys(text)?.into_iter().map(|key| Finding {
            check: CONFIG,
            path: CARGO_CONFIG.to_owned(),
            line: 1,
            detail: format!(
                "{key} changes how every crate compiles or lints; set it in the job that needs it"
            ),
        }));
    }
    for source in &tree.sources {
        findings.extend(broad_lines(&source.text)?.into_iter().map(|line| {
            Finding {
                check: BROAD,
                path: source.path.clone(),
                line,
                detail: "allow no lint group, warnings or unsafe_code, and deny no warnings; \
                     name each lint in an `expect` with a reason"
                    .to_owned(),
            }
        }));
    }
    Ok(findings)
}

fn roots(tree: &Tree, directory: &str) -> Result<Vec<Finding>, String> {
    let mut findings = Vec::new();
    let paths = ROOTS
        .iter()
        .map(|root| format!("{directory}/{root}"))
        .collect::<Vec<_>>();
    for source in tree
        .sources
        .iter()
        .filter(|source| paths.contains(&source.path))
    {
        findings.extend(
            missing_denies(&source.text)
                .map_err(|error| format!("{ROOT}: {}: {error}", source.path))?
                .into_iter()
                .map(|lint| Finding {
                    check: ROOT,
                    path: source.path.clone(),
                    line: 1,
                    detail: format!("the crate root denies no {lint} outside tests"),
                }),
        );
    }
    Ok(findings)
}

fn missing_levels(text: &str, workspace: Option<&str>) -> Result<Vec<Level>, String> {
    let manifest = text
        .parse::<toml::Table>()
        .map_err(|error| format!("{TABLE}: parse a manifest: {error}"))?;
    let lints = manifest.get("lints");
    let inherits = lints
        .and_then(|lints| lints.get("workspace"))
        .and_then(toml::Value::as_bool)
        == Some(true);
    if !inherits {
        return Ok(missing_in(lints));
    }
    let workspace = workspace
        .unwrap_or_default()
        .parse::<toml::Table>()
        .map_err(|error| format!("{TABLE}: parse {WORKSPACE_MANIFEST}: {error}"))?;
    let inherited = workspace
        .get("workspace")
        .and_then(|table| table.get("lints"));
    Ok(missing_in(inherited))
}

fn missing_in(lints: Option<&toml::Value>) -> Vec<Level> {
    TABLE_LEVELS
        .iter()
        .filter(|(group, name, levels)| {
            let entry = lints
                .and_then(|lints| lints.get(group))
                .and_then(|group| group.get(name));
            let level = entry
                .and_then(toml::Value::as_str)
                .or_else(|| entry?.get("level")?.as_str());
            !level.is_some_and(|level| levels.contains(&level))
        })
        .copied()
        .collect()
}

fn missing_denies(text: &str) -> Result<Vec<&'static str>, String> {
    let file = syn::parse_file(text).map_err(|error| format!("parse: {error}"))?;
    let mut denied = Vec::new();
    for attribute in &file.attrs {
        let syn::Meta::List(list) = &attribute.meta else {
            continue;
        };
        if list.path.is_ident("deny") || list.path.is_ident("forbid") {
            denied.extend(lint_names(&list.tokens));
        } else if list.path.is_ident("cfg_attr") {
            denied.extend(outside_tests(&list.tokens));
        }
    }
    Ok(ROOT_DENIES
        .iter()
        .copied()
        .filter(|lint| !denied.iter().any(|name| name == lint))
        .collect())
}

fn outside_tests(tokens: &TokenStream) -> Vec<String> {
    let tokens = tokens.clone().into_iter().collect::<Vec<_>>();
    let [
        TokenTree::Ident(not),
        TokenTree::Group(predicate),
        TokenTree::Punct(_),
        rest @ ..,
    ] = tokens.as_slice()
    else {
        return Vec::new();
    };
    if not != "not" || predicate.stream().to_string() != "test" {
        return Vec::new();
    }
    let mut names = Vec::new();
    for pair in rest.windows(2) {
        if let [TokenTree::Ident(level), TokenTree::Group(group)] = pair
            && (level == "deny" || level == "forbid")
        {
            names.extend(lint_names(&group.stream()));
        }
    }
    names
}

fn lint_names(tokens: &TokenStream) -> Vec<String> {
    tokens
        .to_string()
        .split(',')
        .map(|name| name.split_whitespace().collect::<String>())
        .filter(|name| !name.is_empty())
        .collect()
}

fn config_keys(text: &str) -> Result<Vec<String>, String> {
    let config = text
        .parse::<toml::Table>()
        .map_err(|error| format!("{CONFIG}: parse {CARGO_CONFIG}: {error}"))?;
    let mut found = Vec::new();
    let mut tables = vec![(String::new(), &config)];
    // Bound: each table is pushed once, and the file holds finitely many.
    while let Some((prefix, table)) = tables.pop() {
        for (key, value) in table {
            let path = if prefix.is_empty() {
                key.clone()
            } else {
                format!("{prefix}.{key}")
            };
            if let Some(child) = value.as_table() {
                tables.push((path.clone(), child));
            }
            if CONFIG_KEYS.contains(&key.to_ascii_lowercase().as_str()) || path == "build.target" {
                found.push(path);
            }
        }
    }
    found.sort();
    Ok(found)
}

fn broad_lines(text: &str) -> Result<Vec<usize>, String> {
    let stream = text
        .parse::<TokenStream>()
        .map_err(|error| format!("{BROAD}: tokenize: {error}"))?;
    let mut found = Vec::new();
    let mut streams = vec![stream];
    // Bound: each group's stream is pushed once, and a file holds finitely many.
    while let Some(stream) = streams.pop() {
        let tokens = stream.into_iter().collect::<Vec<_>>();
        for pair in tokens.windows(2) {
            if let [TokenTree::Ident(level), TokenTree::Group(group)] = pair
                && group.delimiter() == Delimiter::Parenthesis
                && broad(&level.to_string(), &lint_names(&group.stream()))
            {
                found.push(level.span().start().line);
            }
        }
        streams.extend(tokens.into_iter().filter_map(|token| match token {
            TokenTree::Group(group) => Some(group.stream()),
            _ => None,
        }));
    }
    found.sort_unstable();
    found.dedup();
    Ok(found)
}

fn broad(level: &str, names: &[String]) -> bool {
    match level {
        "allow" => names
            .iter()
            .any(|name| BROAD_ALLOWS.contains(&name.as_str())),
        "deny" => names.iter().any(|name| name == "warnings"),
        _ => false,
    }
}
