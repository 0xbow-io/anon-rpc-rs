use super::{Finding, cfg::skipped, scope, tree::Tree};
use crate::rust::{self, Event, ItemKind, NodeKind, Syntax};

const CHECK: &str = "debug-assertion";

const DEBUG_ASSERTIONS: &[&str] = &["debug_assert", "debug_assert_eq", "debug_assert_ne"];

const NEGATIVE: &str = r#"
fn checked(count: u32) -> u32 {
    debug_assert!(count < 8);
    assert!(count < 16);
    count
}

#[cfg(feature = "sim")]
fn expensive(count: u32) { debug_assert_eq!(count, 1); }

fn nested(count: u32) { if count > 0 { std::debug_assert_ne!(count, 3, "{count}"); } }
"#;

const NEGATIVE_EXPECTED: &[usize] = &[3, 11];

pub(crate) fn self_test() -> Result<(), String> {
    let found = debug_assertions("negative.rs", NEGATIVE)?;
    if found != NEGATIVE_EXPECTED {
        return Err(format!(
            "{CHECK}-scan-negative: the scan found lines {found:?} in its negative case, not \
             {NEGATIVE_EXPECTED:?}"
        ));
    }
    Ok(())
}

pub(crate) fn check(tree: &Tree) -> Vec<Finding> {
    let mut findings = Vec::new();
    for modules in scope::crates(tree) {
        for module in modules {
            let source = module.source;
            for line in scan(source.syntax()) {
                findings.push(Finding {
                    check: CHECK,
                    path: source.path.clone(),
                    line,
                    detail: "make it an `assert!`, or put an expensive one behind the `sim` or \
                             `fuzz` feature"
                        .to_owned(),
                });
            }
        }
    }
    findings
}

fn debug_assertions(path: &str, text: &str) -> Result<Vec<usize>, String> {
    let parsed = rust::parse(text).map_err(|error| format!("parse {path}: {error}"))?;
    Ok(scan(parsed.view(text)))
}

fn scan(syntax: Syntax<'_>) -> Vec<usize> {
    let mut lines = Vec::new();
    let mut walk = syntax.walk();
    // Bound: each event advances the walk through a finite node list.
    while let Some(event) = walk.next_event() {
        match event {
            Event::Enter(node) => {
                let Some(item) = syntax.node_item(node) else {
                    continue;
                };
                let guarded = matches!(
                    item.kind,
                    ItemKind::Mod | ItemKind::Impl | ItemKind::Fn | ItemKind::ImplFn
                );
                if guarded && skipped(&syntax, &item.attrs) {
                    walk.skip();
                }
            }
            Event::Leaf(node) => {
                let Some(NodeKind::Macro { path, .. }) = syntax.node_kind(node) else {
                    continue;
                };
                if let Some(&segment) = syntax.segment_tokens(path.clone()).last()
                    && DEBUG_ASSERTIONS.contains(&syntax.text(segment))
                {
                    lines.push(syntax.line(segment));
                }
            }
            Event::Exit(_) => {}
        }
    }
    lines
}
