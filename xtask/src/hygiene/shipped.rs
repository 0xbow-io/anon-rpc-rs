use std::path::Path;

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use syn::visit::Visit;

use super::{
    cfg::skipped,
    scope::SHIPPED_CRATES,
    tree::{Source, Tree},
};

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
    pub(crate) tokens: TokenStream,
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

pub(crate) fn files(tree: &Tree) -> Result<Vec<File<'_>>, String> {
    let mut files = Vec::new();
    let mut tooling_modules = Vec::new();
    for source in tree.sources.iter().filter(|source| ships(source)) {
        let (file, modules) = parse(source)?;
        tooling_modules.extend(modules);
        files.push(file);
    }
    files.retain(|file| {
        !tooling_modules.iter().any(|module| {
            file.path == format!("{module}.rs") || file.path.starts_with(&format!("{module}/"))
        })
    });
    Ok(files)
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

pub(crate) fn parse(source: &Source) -> Result<(File<'_>, Vec<String>), String> {
    let syntax =
        syn::parse_file(&source.text).map_err(|error| format!("parse {}: {error}", source.path))?;
    let mut tooling = Tooling {
        spans: Vec::new(),
        modules: Vec::new(),
    };
    tooling.visit_file(&syntax);
    let tokens = source
        .text
        .parse::<TokenStream>()
        .map_err(|error| format!("lex {}: {error}", source.path))?;
    let file = Path::new(&source.path);
    let directory = match file.file_stem().and_then(|stem| stem.to_str()) {
        Some("lib" | "main" | "mod") | None => file.parent().unwrap_or(Path::new("")).to_path_buf(),
        Some(stem) => file.with_file_name(stem),
    };
    let modules = tooling
        .modules
        .iter()
        .map(|name| directory.join(name).to_string_lossy().replace('\\', "/"))
        .collect();
    let file = File {
        path: &source.path,
        text: &source.text,
        tokens,
        spans: tooling.spans,
    };
    Ok((file, modules))
}

pub(crate) fn runs(tokens: TokenStream) -> Vec<Vec<TokenTree>> {
    let mut runs = Vec::new();
    let mut streams = vec![tokens];
    // Bound: each group's stream is pushed once, and a file holds finitely many.
    while let Some(stream) = streams.pop() {
        let run = stream.into_iter().collect::<Vec<_>>();
        for token in &run {
            if let TokenTree::Group(group) = token
                && !is_doc(group)
            {
                streams.push(group.stream());
            }
        }
        runs.push(run);
    }
    runs
}

fn is_doc(group: &proc_macro2::Group) -> bool {
    group.delimiter() == Delimiter::Bracket
        && matches!(group.stream().into_iter().next(), Some(TokenTree::Ident(ident)) if ident == "doc")
}

struct Tooling {
    spans: Vec<(usize, usize)>,
    modules: Vec<String>,
}

impl Tooling {
    fn skip(&mut self, attributes: &[syn::Attribute], span: proc_macro2::Span) -> bool {
        if skipped(attributes) {
            self.spans.push((span.start().line, span.end().line));
            return true;
        }
        false
    }
}

impl<'ast> Visit<'ast> for Tooling {
    fn visit_item(&mut self, node: &'ast syn::Item) {
        let attributes = match node {
            syn::Item::Const(item) => &item.attrs,
            syn::Item::Fn(item) => &item.attrs,
            syn::Item::Impl(item) => &item.attrs,
            syn::Item::Mod(item) => &item.attrs,
            syn::Item::Static(item) => &item.attrs,
            syn::Item::Use(item) => &item.attrs,
            _ => return syn::visit::visit_item(self, node),
        };
        if !self.skip(attributes, syn::spanned::Spanned::span(node)) {
            syn::visit::visit_item(self, node);
        } else if let syn::Item::Mod(module) = node
            && module.content.is_none()
        {
            self.modules.push(module.ident.to_string());
        }
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if !self.skip(&node.attrs, syn::spanned::Spanned::span(node)) {
            syn::visit::visit_impl_item_fn(self, node);
        }
    }
}
