use std::path::Path;

use super::{
    cfg::skipped,
    scope::SHIPPED_CRATES,
    tree::{Source, Tree},
};
use crate::rust::{self, Event, ItemKind, Syntax};

const TOOLING_SEGMENTS: &[&str] = &[
    "bench",
    "benches",
    "compare",
    "examples",
    "extensions",
    "fuzz",
    "tests",
    "vectors",
];

pub(crate) struct File<'a> {
    pub(crate) path: &'a str,
    pub(crate) text: &'a str,
    pub(crate) syntax: Syntax<'a>,
    spans: Vec<(usize, usize)>,
}

impl File<'_> {
    pub(crate) fn ships(&self, line: usize) -> bool {
        !self
            .spans
            .iter()
            .any(|&(start, end)| (start..=end).contains(&line))
    }
}

pub(crate) fn files(tree: &Tree) -> Vec<File<'_>> {
    let mut files = Vec::new();
    let mut tooling_modules = Vec::new();
    for source in tree.sources.iter().filter(|source| ships(source)) {
        let (file, modules) = parse(source);
        tooling_modules.extend(modules);
        files.push(file);
    }
    files.retain(|file| {
        !tooling_modules.iter().any(|module| {
            file.path == format!("{module}.rs") || file.path.starts_with(&format!("{module}/"))
        })
    });
    files
}

fn ships(source: &Source) -> bool {
    !source.test
        && !source.generated
        && SHIPPED_CRATES
            .iter()
            .any(|directory| source.path.starts_with(&format!("{directory}/src/")))
        && !source.path.split('/').any(|segment| {
            TOOLING_SEGMENTS.contains(&segment)
                || segment.ends_with("-bench")
                || segment.ends_with("-fuzz")
        })
}

pub(crate) fn parse(source: &Source) -> (File<'_>, Vec<String>) {
    let syntax = source.syntax();
    let (spans, names) = tooling(syntax);
    let file = Path::new(&source.path);
    let directory = match file.file_stem().and_then(|stem| stem.to_str()) {
        Some("lib" | "main" | "mod") | None => file.parent().unwrap_or(Path::new("")).to_path_buf(),
        Some(stem) => file.with_file_name(stem),
    };
    let modules = names
        .iter()
        .map(|name| directory.join(name).to_string_lossy().replace('\\', "/"))
        .collect();
    let file = File {
        path: &source.path,
        text: &source.text,
        syntax,
        spans,
    };
    (file, modules)
}

pub(crate) fn runs(syntax: Syntax<'_>) -> Vec<Vec<rust::Tree>> {
    let mut runs = Vec::new();
    let mut streams = vec![syntax.all()];
    // Bound: each group's stream is pushed once, and a file holds finitely many.
    while let Some(stream) = streams.pop() {
        let run = syntax.stream(stream);
        for tree in &run {
            if let rust::Tree::Group(open) = *tree {
                streams.push(syntax.group(open));
            }
        }
        runs.push(run);
    }
    runs
}

fn tooling(syntax: Syntax<'_>) -> (Vec<(usize, usize)>, Vec<String>) {
    let mut spans = Vec::new();
    let mut modules = Vec::new();
    let mut walk = syntax.walk();
    // Bound: each event advances the walk through a finite node list.
    while let Some(event) = walk.next_event() {
        let Event::Enter(node) = event else {
            continue;
        };
        let Some(item) = syntax.node_item(node) else {
            continue;
        };
        let guarded = matches!(
            item.kind,
            ItemKind::Const
                | ItemKind::Fn
                | ItemKind::Impl
                | ItemKind::Mod
                | ItemKind::Static
                | ItemKind::Use
                | ItemKind::ImplFn
        );
        if !guarded || !skipped(&syntax, &item.attrs) {
            continue;
        }
        walk.skip();
        let end = syntax
            .tokens
            .get(item.last)
            .map_or(0, |token| token.end_line);
        spans.push((syntax.line(item.first), end));
        if item.kind == ItemKind::Mod && item.body.is_none() {
            modules.push(item.ident.map_or("", |ident| syntax.text(ident)).to_owned());
        }
    }
    (spans, modules)
}
