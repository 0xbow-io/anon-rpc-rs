use syn::visit::Visit;

use super::{Finding, cfg::skipped, scope, tree::Tree};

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

pub(crate) fn check(tree: &Tree) -> Result<Vec<Finding>, String> {
    let mut findings = Vec::new();
    for modules in scope::crates(tree) {
        for module in modules {
            let source = module.source;
            for (line, name, lines) in long_functions(&source.path, &source.text)? {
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
    Ok(findings)
}

fn long_functions(path: &str, text: &str) -> Result<Vec<(usize, String, usize)>, String> {
    let syntax = syn::parse_file(text).map_err(|error| format!("parse {path}: {error}"))?;
    let mut finder = Finder { found: Vec::new() };
    finder.visit_file(&syntax);
    Ok(finder.found)
}

struct Finder {
    found: Vec<(usize, String, usize)>,
}

impl Finder {
    fn measure(&mut self, signature: &syn::Signature, block: &syn::Block) {
        let start = signature.fn_token.span.start().line;
        let end = block.brace_token.span.close().start().line;
        let lines = end.saturating_sub(start) + 1;
        if lines > FN_LINES_MAX {
            self.found.push((start, signature.ident.to_string(), lines));
        }
    }
}

impl<'ast> Visit<'ast> for Finder {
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

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if !skipped(&node.attrs) {
            self.measure(&node.sig, &node.block);
            syn::visit::visit_item_fn(self, node);
        }
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if !skipped(&node.attrs) {
            self.measure(&node.sig, &node.block);
            syn::visit::visit_impl_item_fn(self, node);
        }
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        if skipped(&node.attrs) {
            return;
        }
        if let Some(block) = &node.default {
            self.measure(&node.sig, block);
        }
        syn::visit::visit_trait_item_fn(self, node);
    }
}
