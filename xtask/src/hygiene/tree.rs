use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::Command,
};

use super::cfg::marks_test_scope;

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
            texts.insert(path.clone(), text);
        }
        let test_paths = test_sources(&texts)?;
        let sources = texts
            .into_iter()
            .map(|(path, text)| Source {
                test: test_paths.contains(&path),
                generated: text
                    .lines()
                    .take(GENERATED_MARKER_LINES)
                    .any(|line| GENERATED_MARKERS.iter().any(|marker| line.contains(marker))),
                path,
                text,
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

fn test_sources(texts: &BTreeMap<String, String>) -> Result<BTreeSet<String>, String> {
    let mut test_children = BTreeMap::new();
    let mut all_children = BTreeMap::new();
    for (path, text) in texts {
        let syntax = syn::parse_file(text).map_err(|error| format!("parse {path}: {error}"))?;
        let source_dir = Path::new(path).parent().unwrap_or_else(|| Path::new(""));
        let module_dir = module_directory(path);
        let walk = |inherited| -> Result<Vec<String>, String> {
            let found = child_modules(&syntax.items, source_dir, &module_dir, inherited)?;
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

struct Scope<'a> {
    items: &'a [syn::Item],
    module_dir: PathBuf,
    inside_inline: bool,
    test: bool,
    depth: usize,
}

fn child_modules(
    items: &[syn::Item],
    source_dir: &Path,
    module_dir: &Path,
    inherited: bool,
) -> Result<Vec<String>, String> {
    let mut found = Vec::new();
    let mut scopes = vec![Scope {
        items,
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
        for item in scope.items {
            if scope.test
                && let Some(included) = included_source(item, source_dir)
            {
                found.push(included);
                continue;
            }
            let syn::Item::Mod(module) = item else {
                continue;
            };
            let test = scope.test || marks_test_scope(&module.attrs);
            let declared_in = if scope.inside_inline {
                scope.module_dir.as_path()
            } else {
                source_dir
            };
            if let Some((_, items)) = &module.content {
                let module_dir = explicit_path(module).map_or_else(
                    || scope.module_dir.join(module.ident.to_string()),
                    |path| declared_in.join(path),
                );
                scopes.push(Scope {
                    items,
                    module_dir,
                    inside_inline: true,
                    test,
                    depth: scope.depth + 1,
                });
            } else if test {
                found.extend(module_candidates(declared_in, &scope.module_dir, module));
            }
        }
    }
    Ok(found)
}

fn included_source(item: &syn::Item, source_dir: &Path) -> Option<String> {
    let syn::Item::Macro(item) = item else {
        return None;
    };
    if !item.mac.path.is_ident("include") {
        return None;
    }
    let file = item.mac.parse_body::<syn::LitStr>().ok()?.value();
    Some(slashed(&source_dir.join(file)))
}

fn module_candidates(declared_in: &Path, module_dir: &Path, module: &syn::ItemMod) -> Vec<String> {
    if let Some(path) = explicit_path(module) {
        return vec![slashed(&declared_in.join(path))];
    }
    let name = module.ident.to_string();
    vec![
        slashed(&module_dir.join(format!("{name}.rs"))),
        slashed(&module_dir.join(name).join("mod.rs")),
    ]
}

fn explicit_path(module: &syn::ItemMod) -> Option<String> {
    module.attrs.iter().find_map(|attribute| {
        if !attribute.path().is_ident("path") {
            return None;
        }
        let syn::Meta::NameValue(value) = &attribute.meta else {
            return None;
        };
        let syn::Expr::Lit(expression) = &value.value else {
            return None;
        };
        let syn::Lit::Str(path) = &expression.lit else {
            return None;
        };
        Some(path.value())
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
