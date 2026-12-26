use super::{Finding, cfg::skipped, scope, tree::Tree};
use crate::rust::{self, Event, ItemKind, Syntax};

const CHECK: &str = "fn-length";

const FN_LINES_MAX: usize = 70;

const NEGATIVE_EXPECTED: &[(usize, &str, usize)] = &[(2, "long", 72), (145, "method", 71)];

pub(crate) fn self_test() -> Result<(), String> {
    let negative = negative();
    let found = long_functions("negative.rs", &negative)?;
    let found = found
        .iter()
        .map(|(line, name, lines)| (*line, name.as_str(), *lines))
        .collect::<Vec<_>>();
    if found != NEGATIVE_EXPECTED {
        return Err(format!(
            "{CHECK}-scan-negative: the scan found {found:?} in its negative case, not \
             {NEGATIVE_EXPECTED:?}"
        ));
    }
    Ok(())
}

fn negative() -> String {
    let body = |lines: usize| "    step();\n".repeat(lines);
    format!(
        "\nfn long() {{\n{}}}\nfn short() {{\n{}}}\nimpl Thing {{\nfn method() {{\n{}}}\n}}\n\
         #[cfg(test)]\nfn tested() {{\n{}}}\n",
        body(70),
        body(68),
        body(69),
        body(80),
    )
}

pub(crate) fn check(tree: &Tree) -> Vec<Finding> {
    let mut findings = Vec::new();
    for modules in scope::crates(tree) {
        for module in modules {
            let source = module.source;
            for (line, name, lines) in measure(source.syntax()) {
                findings.push(Finding {
                    check: CHECK,
                    path: source.path.clone(),
                    line,
                    detail: format!(
                        "{name} spans {lines} lines, over FN_LINES_MAX ({FN_LINES_MAX}); split it"
                    ),
                });
            }
        }
    }
    findings
}

fn long_functions(path: &str, text: &str) -> Result<Vec<(usize, String, usize)>, String> {
    let parsed = rust::parse(text).map_err(|error| format!("parse {path}: {error}"))?;
    Ok(measure(parsed.view(text)))
}

fn measure(syntax: Syntax<'_>) -> Vec<(usize, String, usize)> {
    let mut found = Vec::new();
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
            ItemKind::Mod | ItemKind::Impl | ItemKind::Fn | ItemKind::ImplFn | ItemKind::TraitFn
        );
        if guarded && skipped(&syntax, &item.attrs) {
            walk.skip();
            continue;
        }
        let function = matches!(
            item.kind,
            ItemKind::Fn | ItemKind::ImplFn | ItemKind::TraitFn
        );
        if let (true, Some(body)) = (function, item.body) {
            let start = syntax.line(item.keyword);
            let end = syntax.line(syntax.close(body));
            let lines = end.saturating_sub(start) + 1;
            if lines > FN_LINES_MAX {
                let name = item.ident.map_or("", |ident| syntax.text(ident));
                found.push((start, name.to_owned(), lines));
            }
        }
    }
    found
}
