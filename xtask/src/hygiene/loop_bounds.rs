use syn::visit::Visit;

use super::{Finding, cfg::skipped, scope, tree::Tree};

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

pub(crate) fn check(tree: &Tree) -> Result<Vec<Finding>, String> {
    let mut findings = Vec::new();
    for modules in scope::crates(tree) {
        for module in modules {
            let source = module.source;
            for (line, function) in unbounded(&source.path, &source.text)? {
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
    Ok(findings)
}

fn unbounded<'a>(path: &str, text: &'a str) -> Result<Vec<(usize, String)>, String> {
    let syntax = syn::parse_file(text).map_err(|error| format!("parse {path}: {error}"))?;
    let lines = text.lines().collect::<Vec<_>>();
    let mut finder = Finder::<'a> {
        lines,
        functions: Vec::new(),
        found: Vec::new(),
    };
    finder.visit_file(&syntax);
    Ok(finder.found)
}

struct Finder<'a> {
    lines: Vec<&'a str>,
    functions: Vec<String>,
    found: Vec<(usize, String)>,
}

impl Finder<'_> {
    fn loop_at(&mut self, line: usize, bound: &BoundFinder) {
        if bound.found || self.marked(line) {
            return;
        }
        let function = self.functions.last().cloned().unwrap_or_default();
        self.found.push((line, function));
    }

    fn marked(&self, line: usize) -> bool {
        self.lines
            .get(..line.saturating_sub(1))
            .unwrap_or_default()
            .iter()
            .rev()
            .map(|text| text.trim())
            .take_while(|text| text.starts_with("//") || text.starts_with("#["))
            .any(|text| text.starts_with(BOUND_MARKER))
    }

    fn enter(&mut self, attributes: &[syn::Attribute], name: &syn::Ident) -> bool {
        if skipped(attributes) {
            return false;
        }
        self.functions.push(name.to_string());
        true
    }
}

impl<'ast> Visit<'ast> for Finder<'_> {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if !skipped(&node.attrs) {
            syn::visit::visit_item_mod(self, node);
        }
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if !skipped(&node.attrs) {
            syn::visit::visit_item_impl(self, node);
        }
    }

    fn visit_item_const(&mut self, node: &'ast syn::ItemConst) {
        if self.enter(&node.attrs, &node.ident) {
            syn::visit::visit_item_const(self, node);
            self.functions.pop();
        }
    }

    fn visit_item_static(&mut self, node: &'ast syn::ItemStatic) {
        if self.enter(&node.attrs, &node.ident) {
            syn::visit::visit_item_static(self, node);
            self.functions.pop();
        }
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if self.enter(&node.attrs, &node.sig.ident) {
            syn::visit::visit_item_fn(self, node);
            self.functions.pop();
        }
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if self.enter(&node.attrs, &node.sig.ident) {
            syn::visit::visit_impl_item_fn(self, node);
            self.functions.pop();
        }
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        if self.enter(&node.attrs, &node.sig.ident) {
            syn::visit::visit_trait_item_fn(self, node);
            self.functions.pop();
        }
    }

    fn visit_expr_loop(&mut self, node: &'ast syn::ExprLoop) {
        let mut bound = BoundFinder { found: false };
        bound.visit_block(&node.body);
        self.loop_at(node.loop_token.span.start().line, &bound);
        syn::visit::visit_expr_loop(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        let mut bound = BoundFinder { found: false };
        bound.visit_expr(&node.cond);
        bound.visit_block(&node.body);
        self.loop_at(node.while_token.span.start().line, &bound);
        syn::visit::visit_expr_while(self, node);
    }
}

struct BoundFinder {
    found: bool,
}

impl<'ast> Visit<'ast> for BoundFinder {
    fn visit_ident(&mut self, ident: &'ast proc_macro2::Ident) {
        self.found |= is_bound_name(&ident.to_string());
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        let mut streams = vec![node.tokens.clone()];
        // Bound: each group's stream is pushed once, and a macro call holds finitely many.
        while let Some(stream) = streams.pop() {
            for token in stream {
                match token {
                    proc_macro2::TokenTree::Ident(ident) => {
                        self.found |= is_bound_name(&ident.to_string());
                    }
                    proc_macro2::TokenTree::Group(group) => streams.push(group.stream()),
                    proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => {}
                }
            }
        }
        syn::visit::visit_macro(self, node);
    }
}

fn is_bound_name(name: &str) -> bool {
    name.chars().all(|character| {
        character.is_ascii_uppercase() || character.is_ascii_digit() || character == '_'
    }) && name.split('_').any(|segment| segment == "MAX")
}
