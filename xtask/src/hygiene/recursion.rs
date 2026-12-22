use std::collections::BTreeMap;

use super::{Finding, scope, tree::Tree};
use crate::rust::{self, Syntax};

mod call_graph;
mod cycles;
mod resolve;

use call_graph::{FileGraph, Function, Imports};

const CHECK: &str = "recursion";

const NEGATIVE: &str = r#"
fn countdown(steps: u32) -> u32 { if steps == 0 { 0 } else { countdown(steps - 1) } }

fn even(steps: u32) -> bool { steps == 0 || odd(steps - 1) }
fn odd(steps: u32) -> bool { steps != 0 && even(steps - 1) }

fn walk(trees: &[Tree]) -> usize { trees.iter().map(walk_one).sum() }
fn walk_one(tree: &Tree) -> usize { walk(&tree.children) }

struct Tree { children: Vec<Tree> }

impl Tree {
    fn visit(&self, budget: u32) {
        if budget > 0 {
            self.visit(budget - 1);
        }
    }
    fn deeper(&self, other: &Self) -> bool { other.deeper(self) }
    fn size(&self) -> usize { 1 + Self::size_of(&self.children) }
    fn size_of(children: &[Tree]) -> usize { children.iter().map(Tree::size).sum() }
}

mod inner {
    pub(super) fn ping(steps: u32) { if steps > 0 { super::pong(steps - 1) } }
}
fn pong(steps: u32) { if steps > 0 { inner::ping(steps - 1) } }

mod deep {
    pub(super) mod deeper {
        pub(crate) fn far(steps: u32) { if steps > 0 { crate::near(steps - 1) } }
    }
}
use deep::deeper::far as reexported;
fn near(steps: u32) { if steps > 0 { reexported(steps - 1) } }

fn logged(steps: u32) { if steps > 0 { println!("{}", logged_twice(steps)) } }
fn logged_twice(steps: u32) -> u32 { logged(steps - 1); steps }

#[cfg(feature = "tor")]
fn shipped(steps: u32) -> u32 { if steps == 0 { 0 } else { shipped(steps - 1) } }

#[cfg(test)]
fn tested(steps: u32) -> u32 { if steps == 0 { 0 } else { tested(steps - 1) } }

#[cfg(any(test, feature = "sim"))]
fn simulated(steps: u32) -> u32 { if steps == 0 { 0 } else { simulated(steps - 1) } }

struct Meters(u64);

impl core::fmt::Display for Meters {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.0.fmt(formatter)
    }
}

impl Tree {
    fn len(&self) -> usize { let children = &self.children; children.len() }
}

impl<T: Clone> Clone for Wrapper<T> {
    fn clone(&self) -> Self { let inner = &self.0; Wrapper(inner.clone()) }
}

fn field(object: &Tree, field: usize) -> Option<&Tree> { object.children.get(field) }

fn summed(trees: &[Tree]) -> usize {
    let mut pending = trees.iter().collect::<Vec<_>>();
    let mut total = 0;
    while let Some(tree) = pending.pop() {
        total += 1;
        pending.extend(&tree.children);
    }
    total
}
"#;

const NEGATIVE_EXPECTED: &[&[&str]] = &[
    &["countdown"],
    &["even", "odd"],
    &["walk", "walk_one"],
    &["visit"],
    &["deeper"],
    &["size", "size_of"],
    &["ping", "pong"],
    &["far", "near"],
    &["logged", "logged_twice"],
    &["shipped"],
];

pub(crate) fn self_test() -> Result<(), String> {
    let parsed = rust::parse(NEGATIVE).map_err(|error| format!("parse negative.rs: {error}"))?;
    let (functions, cycles) = graph(&[("negative.rs", Vec::new(), parsed.view(NEGATIVE))]);
    let found = cycles
        .iter()
        .map(|cycle| {
            cycle
                .iter()
                .filter_map(|position| functions.get(*position))
                .map(|function| function.name.as_str())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    if found != NEGATIVE_EXPECTED {
        return Err(format!(
            "{CHECK}-scan-negative: the scan found {found:?} in its negative case, not \
             {NEGATIVE_EXPECTED:?}"
        ));
    }
    Ok(())
}

pub(crate) fn check(tree: &Tree) -> Vec<Finding> {
    let mut findings = Vec::new();
    for modules in scope::crates(tree) {
        let sources = modules
            .iter()
            .map(|module| {
                (
                    module.source.path.as_str(),
                    module.path.clone(),
                    module.source.syntax(),
                )
            })
            .collect::<Vec<_>>();
        let (functions, cycles) = graph(&sources);
        for cycle in cycles {
            let Some(first) = cycle.first().and_then(|position| functions.get(*position)) else {
                continue;
            };
            findings.push(Finding {
                check: CHECK,
                path: first.file.clone(),
                line: first.line,
                detail: format!(
                    "cycle {}; rewrite it as a loop over an explicit stack with a named bound",
                    describe(&functions, &cycle)
                ),
            });
        }
    }
    findings
}

type Graph = (Vec<Function>, Vec<Vec<usize>>);

fn graph(sources: &[(&str, Vec<String>, Syntax<'_>)]) -> Graph {
    let mut graphs = Vec::new();
    for (path, module, syntax) in sources {
        graphs.push(call_graph::read_file(path, module.clone(), *syntax));
    }
    let (functions, imports) = merge(graphs);
    let edges = resolve::Index::new(&functions, &imports).edges();
    let mut cycles = cycles::cycles(&edges);
    cycles.sort_unstable();
    (functions, cycles)
}

fn merge(graphs: Vec<FileGraph>) -> (Vec<Function>, BTreeMap<Vec<String>, Imports>) {
    let skipped = graphs
        .iter()
        .flat_map(|graph| graph.skipped_modules.iter().cloned())
        .collect::<Vec<_>>();
    let mut functions = Vec::new();
    let mut imports = BTreeMap::<Vec<String>, Imports>::new();
    for graph in graphs {
        let in_skipped = |module: &[String]| {
            skipped
                .iter()
                .any(|prefix| module.starts_with(prefix.as_slice()))
        };
        functions.extend(
            graph
                .functions
                .into_iter()
                .filter(|function| !in_skipped(&function.module)),
        );
        for (module, scope) in graph.imports {
            let entry = imports.entry(module).or_default();
            entry.names.extend(scope.names);
            entry.globs.extend(scope.globs);
        }
    }
    (functions, imports)
}

fn describe(functions: &[Function], cycle: &[usize]) -> String {
    cycle
        .iter()
        .filter_map(|position| functions.get(*position))
        .map(|function| {
            let name = function.owner.as_ref().map_or_else(
                || function.name.clone(),
                |owner| format!("{owner}::{}", function.name),
            );
            format!("{}:{} {name}", function.file, function.line)
        })
        .collect::<Vec<_>>()
        .join(" <-> ")
}
