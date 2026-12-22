use super::{Finding, cfg::skipped, scope, tree::Tree};
use crate::rust::{self, Event, ItemKind, Kind, Meta, NodeKind, Syntax};

const CHECK: &str = "loop-bound";

const BOUND_MARKER: &str = "// Bound:";

const NEGATIVE: &str = r"
fn spins() { loop { tick(); } }

fn waits(remaining: &mut u32) { while *remaining > 0 { tick(); } }

fn retries() {
    let mut attempts = 0;
    loop {
        attempts += 1;
        if attempts > RETRIES_MAX { break; }
    }
}

fn drains(pending: &mut Vec<u8>) {
    // Bound: each byte is popped once.
    while let Some(_) = pending.pop() {}
}

fn polls() { for _ in 0..POLLS_MAX { tick(); } }

#[cfg(test)]
fn tested() { loop { tick(); } }
";

const NEGATIVE_EXPECTED: &[(usize, &str)] = &[(2, "spins"), (4, "waits")];

pub(crate) fn self_test() -> Result<(), String> {
    let found = unbounded("negative.rs", NEGATIVE)?;
    let found = found
        .iter()
        .map(|(line, function)| (*line, function.as_str()))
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
        for module in modules {
            let source = module.source;
            for (line, function) in scan(source.syntax()) {
                findings.push(Finding {
                    check: CHECK,
                    path: source.path.clone(),
                    line,
                    detail: format!(
                        "loop in {function} states no bound; name the `*_MAX` constant that \
                         ends it, or say why it ends in a `{BOUND_MARKER}` comment above it"
                    ),
                });
            }
        }
    }
    findings
}

fn unbounded(path: &str, text: &str) -> Result<Vec<(usize, String)>, String> {
    let parsed = rust::parse(text).map_err(|error| format!("parse {path}: {error}"))?;
    Ok(scan(parsed.view(text)))
}

fn scan(syntax: Syntax<'_>) -> Vec<(usize, String)> {
    let lines = syntax.text.lines().collect::<Vec<_>>();
    let mut functions: Vec<(usize, &str)> = Vec::new();
    let mut found = Vec::new();
    let mut walk = syntax.walk();
    // Bound: each event advances the walk through a finite node list.
    while let Some(event) = walk.next_event() {
        match event {
            Event::Enter(node) => {
                let Some(item) = syntax.node_item(node) else {
                    continue;
                };
                let named = matches!(
                    item.kind,
                    ItemKind::Const
                        | ItemKind::Static
                        | ItemKind::Fn
                        | ItemKind::ImplFn
                        | ItemKind::TraitFn
                );
                let guarded = named || matches!(item.kind, ItemKind::Mod | ItemKind::Impl);
                if guarded && skipped(&syntax, &item.attrs) {
                    walk.skip();
                } else if named {
                    functions.push((node, item.ident.map_or("", |ident| syntax.text(ident))));
                }
            }
            Event::Exit(node) => {
                if functions.last().is_some_and(|&(open, _)| open == node) {
                    functions.pop();
                }
            }
            Event::Leaf(node) => {
                let (keyword, start) = match syntax.node_kind(node) {
                    Some(&NodeKind::Loop { keyword, open }) => (keyword, open),
                    Some(&NodeKind::While { keyword, .. }) => (keyword, keyword + 1),
                    _ => continue,
                };
                let end = match syntax.node_kind(node) {
                    Some(&NodeKind::Loop { open, .. } | &NodeKind::While { open, .. }) => {
                        syntax.close(open)
                    }
                    _ => continue,
                };
                let line = syntax.line(keyword);
                if names_bound(syntax, start, end) || marked(&lines, line) {
                    continue;
                }
                let function = functions.last().map_or("", |&(_, name)| name);
                found.push((line, function.to_owned()));
            }
        }
    }
    found
}

fn marked(lines: &[&str], line: usize) -> bool {
    lines
        .get(..line.saturating_sub(1))
        .unwrap_or_default()
        .iter()
        .rev()
        .map(|text| text.trim())
        .take_while(|text| text.starts_with("//") || text.starts_with("#["))
        .any(|text| text.starts_with(BOUND_MARKER))
}

fn names_bound(syntax: Syntax<'_>, start: usize, end: usize) -> bool {
    let unvisited = syntax
        .attrs
        .iter()
        .filter(|attribute| (start..end).contains(&attribute.first))
        .filter_map(|attribute| match attribute.meta {
            Meta::List { open } => Some(syntax.group(open)),
            _ => None,
        })
        .collect::<Vec<_>>();
    (start..end).any(|token| {
        matches!(syntax.kind(token), Some(Kind::Ident | Kind::Lifetime))
            && is_bound_name(syntax.name(token))
            && !unvisited.iter().any(|range| range.contains(&token))
    })
}

fn is_bound_name(name: &str) -> bool {
    name.chars().all(|character| {
        character.is_ascii_uppercase() || character.is_ascii_digit() || character == '_'
    }) && name.split('_').any(|segment| segment == "MAX")
}
