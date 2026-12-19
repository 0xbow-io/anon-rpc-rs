use syn::visit::Visit;

use super::{Finding, cfg::skipped, scope, tree::Tree};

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

pub(crate) fn check(tree: &Tree) -> Result<Vec<Finding>, String> {
    let mut findings = Vec::new();
    for modules in scope::crates(tree) {
        for module in modules {
            let source = module.source;
            for line in debug_assertions(&source.path, &source.text)? {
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
    Ok(findings)
}

fn debug_assertions(path: &str, text: &str) -> Result<Vec<usize>, String> {
    let syntax = syn::parse_file(text).map_err(|error| format!("parse {path}: {error}"))?;
    let mut finder = Finder { lines: Vec::new() };
    finder.visit_file(&syntax);
    Ok(finder.lines)
}

struct Finder {
    lines: Vec<usize>,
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
            syn::visit::visit_item_fn(self, node);
        }
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if !skipped(&node.attrs) {
            syn::visit::visit_impl_item_fn(self, node);
        }
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if let Some(segment) = node.path.segments.last()
            && DEBUG_ASSERTIONS.contains(&segment.ident.to_string().as_str())
        {
            self.lines.push(segment.ident.span().start().line);
        }
        syn::visit::visit_macro(self, node);
    }
}
