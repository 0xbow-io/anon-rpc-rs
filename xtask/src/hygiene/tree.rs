use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::Command,
};

use super::cfg::marks_test_scope;
use crate::rust::{self, ItemKind, Kind, LitKind, Meta, Parsed, Syntax, str_value};

const SOURCE_SPECS: &[&str] = &["*.rs", ":(exclude)third_party"];
const MANIFEST_SPECS: &[&str] = &[
    "*/Cargo.toml",
    ".cargo/config.toml",
    ":(exclude)third_party",
];
const TRACKED_FILES_MAX: usize = 20_000;
const GENERATED_MARKERS: &[&str] = &["@generated", "DO NOT EDIT"];
const GENERATED_MARKER_LINES: usize = 5;
const MODULE_NESTING_MAX: usize = 64;

pub(crate) struct Source {
    pub(crate) path: String,
    pub(crate) text: String,
    pub(crate) test: bool,
    pub(crate) generated: bool,
    parsed: Parsed,
}

impl Source {
    pub(crate) fn new(
        path: String,
        text: String,
        in_tests: bool,
        generated: bool,
    ) -> Result<Self, String> {
        let parsed = rust::parse(&text).map_err(|error| format!("parse {path}: {error}"))?;
        Ok(Self {
            path,
            text,
            test: in_tests,
            generated,
            parsed,
        })
    }

    pub(crate) fn syntax(&self) -> Syntax<'_> {
        self.parsed.view(&self.text)
    }
}

pub(crate) struct Tree {
    pub(crate) sources: Vec<Source>,
    pub(crate) packages: BTreeSet<String>,
    pub(crate) manifests: BTreeMap<String, String>,
}

impl Tree {
    pub(crate) fn read(root: &Path) -> Result<Self, String> {
        let paths = tracked(root, SOURCE_SPECS)?;
        let mut texts = BTreeMap::new();
        for path in &paths {
            let text = std::fs::read_to_string(root.join(path))
                .map_err(|error| format!("read {path}: {error}"))?;
            let parsed = rust::parse(&text).map_err(|error| format!("parse {path}: {error}"))?;
            texts.insert(path.clone(), (text, parsed));
        }
        let test_paths = test_sources(&texts)?;
        let sources = texts
            .into_iter()
            .map(|(path, (text, parsed))| Source {
                test: test_paths.contains(&path),
                generated: text
                    .lines()
                    .take(GENERATED_MARKER_LINES)
                    .any(|line| GENERATED_MARKERS.iter().any(|marker| line.contains(marker))),
                path,
                text,
                parsed,
            })
            .collect();
        let mut manifests = BTreeMap::new();
        for path in tracked(root, MANIFEST_SPECS)? {
            let text = std::fs::read_to_string(root.join(&path))
                .map_err(|error| format!("read {path}: {error}"))?;
            manifests.insert(path, text);
        }
        let packages = manifests
            .keys()
            .filter_map(|path| path.strip_suffix("/Cargo.toml"))
            .map(str::to_owned)
            .collect();
        Ok(Self {
            sources,
            packages,
            manifests,
        })
    }

    pub(crate) fn line(&self, path: &str, line: usize) -> &str {
        self.sources
            .iter()
            .find(|source| source.path == path)
            .map(|source| source.text.as_str())
            .or_else(|| self.manifests.get(path).map(String::as_str))
            .and_then(|text| text.lines().nth(line.saturating_sub(1)))
            .unwrap_or("")
    }
}

fn tracked(root: &Path, specs: &[&str]) -> Result<Vec<String>, String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["ls-files", "-z", "--"])
        .args(specs)
        .output()
        .map_err(|error| format!("run git ls-files: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "git ls-files {specs:?}: {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let mut paths = Vec::new();
    for path in output
        .stdout
        .split(|byte| *byte == 0)
        .filter(|path| !path.is_empty())
    {
        if paths.len() == TRACKED_FILES_MAX {
            return Err(format!(
                "git ls-files {specs:?}: more than {TRACKED_FILES_MAX} files"
            ));
        }
        let path =
            std::str::from_utf8(path).map_err(|_| "a tracked path is not UTF-8".to_owned())?;
        paths.push(path.to_owned());
    }
    Ok(paths)
}

fn test_sources(texts: &BTreeMap<String, (String, Parsed)>) -> Result<BTreeSet<String>, String> {
    let mut test_children = BTreeMap::new();
    let mut all_children = BTreeMap::new();
    for (path, (text, parsed)) in texts {
        let syntax = parsed.view(text);
        let source_dir = Path::new(path).parent().unwrap_or_else(|| Path::new(""));
        let module_dir = module_directory(path);
        let walk = |inherited| -> Result<Vec<String>, String> {
            let found = child_modules(syntax, source_dir, &module_dir, inherited)?;
            Ok(found
                .into_iter()
                .filter(|child| texts.contains_key(child))
                .collect())
        };
        test_children.insert(path.as_str(), walk(false)?);
        all_children.insert(path.as_str(), walk(true)?);
    }
    let mut found = texts
        .keys()
        .filter(|path| is_test_path(path))
        .cloned()
        .collect::<BTreeSet<_>>();
    found.extend(test_children.into_values().flatten());
    let mut pending = found.iter().cloned().collect::<Vec<_>>();
    // Bound: a path is queued only when it first joins `found`, and `texts` is finite.
    while let Some(path) = pending.pop() {
        for child in all_children.get(path.as_str()).into_iter().flatten() {
            if found.insert(child.clone()) {
                pending.push(child.clone());
            }
        }
    }
    Ok(found)
}

struct Scope {
    parent: Option<usize>,
    module_dir: PathBuf,
    inside_inline: bool,
    test: bool,
    depth: usize,
}

fn child_modules(
    syntax: Syntax<'_>,
    source_dir: &Path,
    module_dir: &Path,
    inherited: bool,
) -> Result<Vec<String>, String> {
    let mut found = Vec::new();
    let mut scopes = vec![Scope {
        parent: None,
        module_dir: module_dir.to_path_buf(),
        inside_inline: false,
        test: inherited,
        depth: 0,
    }];
    // Bound: each inline module is pushed once, at most MODULE_NESTING_MAX deep.
    while let Some(scope) = scopes.pop() {
        if scope.depth == MODULE_NESTING_MAX {
            return Err(format!("modules nest deeper than {MODULE_NESTING_MAX}"));
        }
        for node in syntax.children(scope.parent) {
            let Some(item) = syntax.node_item(node) else {
                continue;
            };
            if scope.test
                && let Some(included) = included_source(syntax, item, source_dir)
            {
                found.push(included);
                continue;
            }
            if item.kind != ItemKind::Mod {
                continue;
            }
            let test = scope.test || marks_test_scope(&syntax, &item.attrs);
            let declared_in = if scope.inside_inline {
                scope.module_dir.as_path()
            } else {
                source_dir
            };
            let name = item.ident.map_or("", |ident| syntax.text(ident));
            if item.body.is_some() {
                let module_dir = explicit_path(syntax, item).map_or_else(
                    || scope.module_dir.join(name),
                    |path| declared_in.join(path),
                );
                scopes.push(Scope {
                    parent: Some(node),
                    module_dir,
                    inside_inline: true,
                    test,
                    depth: scope.depth + 1,
                });
            } else if test {
                found.extend(module_candidates(
                    declared_in,
                    &scope.module_dir,
                    name,
                    explicit_path(syntax, item),
                ));
            }
        }
    }
    Ok(found)
}

fn included_source(syntax: Syntax<'_>, item: &rust::Item, source_dir: &Path) -> Option<String> {
    if item.kind != ItemKind::Macro {
        return None;
    }
    let [segment] = item.path.as_slice() else {
        return None;
    };
    if syntax.text(*segment) != "include" {
        return None;
    }
    let body = syntax.group(item.body?);
    if body.len() != 1 || syntax.kind(body.start) != Some(Kind::Literal(LitKind::Str)) {
        return None;
    }
    let file = str_value(syntax.text(body.start))?;
    Some(slashed(&source_dir.join(file)))
}

fn module_candidates(
    declared_in: &Path,
    module_dir: &Path,
    name: &str,
    explicit: Option<String>,
) -> Vec<String> {
    if let Some(path) = explicit {
        return vec![slashed(&declared_in.join(path))];
    }
    vec![
        slashed(&module_dir.join(format!("{name}.rs"))),
        slashed(&module_dir.join(name).join("mod.rs")),
    ]
}

fn explicit_path(syntax: Syntax<'_>, item: &rust::Item) -> Option<String> {
    item.attrs.iter().find_map(|&attribute| {
        if !syntax.attr_is(attribute, "path") {
            return None;
        }
        let Meta::NameValue { value } = &syntax.attrs.get(attribute)?.meta else {
            return None;
        };
        if value.len() != 1 || syntax.kind(value.start) != Some(Kind::Literal(LitKind::Str)) {
            return None;
        }
        str_value(syntax.text(value.start))
    })
}

fn slashed(path: &Path) -> String {
    path.to_string_lossy().replace('\\', "/")
}

pub(crate) fn module_directory(path: &str) -> PathBuf {
    let path = Path::new(path);
    let parent = path.parent().unwrap_or_else(|| Path::new(""));
    match path.file_name().and_then(|name| name.to_str()) {
        Some("lib.rs" | "main.rs" | "mod.rs") => parent.to_path_buf(),
        _ => parent.join(path.file_stem().unwrap_or_default()),
    }
}

fn is_test_path(path: &str) -> bool {
    path.contains("/tests/") || path.contains("/src/") && path.ends_with("/tests.rs")
}
