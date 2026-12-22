use std::fmt::Write as _;

use proc_macro2::{Delimiter, LineColumn, Spacing, Span, TokenStream, TokenTree};
use syn::{spanned::Spanned, visit::Visit};

use crate::rust_cmp::Facts;

pub(crate) fn at(position: LineColumn) -> String {
    format!("{}:{}", position.line, position.column)
}

pub(crate) fn span(span: Span) -> String {
    format!("{}-{}", at(span.start()), at(span.end()))
}

fn delim(delimiter: Delimiter) -> char {
    match delimiter {
        Delimiter::Parenthesis => 'p',
        Delimiter::Bracket => 'k',
        Delimiter::Brace => 'b',
        Delimiter::None => 'n',
    }
}

fn is_doc(span: Span) -> bool {
    span.source_text()
        .is_some_and(|text| text.starts_with("//") || text.starts_with("/*"))
}

pub(crate) fn strip(text: &str) -> &str {
    let mut content = text.strip_prefix('\u{feff}').unwrap_or(text);
    if let Some(rest) = content.strip_prefix("#!")
        && !rest
            .trim_start_matches(char::is_whitespace)
            .starts_with('[')
    {
        content = content.find('\n').map_or("", |index| &content[index..]);
    }
    content
}

pub(crate) fn tokens(stream: TokenStream) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![(stream.into_iter().collect::<Vec<_>>().into_iter(), None)];
    // Bound: every group is pushed once, and the text holds finitely many.
    while let Some((trees, close)) = stack.last_mut() {
        let Some(tree) = trees.next() else {
            if let Some(close) = close.take() {
                out.push(close);
            }
            stack.pop();
            continue;
        };
        match tree {
            TokenTree::Ident(ident) => out.push(format!("I {ident} {}", at(ident.span().start()))),
            TokenTree::Literal(literal) => {
                out.push(format!("L {literal} {}", span(literal.span())));
            }
            TokenTree::Punct(punct) if punct.as_char() == '#' && is_doc(punct.span()) => {
                let mut inner = false;
                let rest = trees.as_slice();
                if let Some(TokenTree::Punct(bang)) = rest.first()
                    && bang.as_char() == '!'
                {
                    inner = true;
                    trees.next();
                }
                trees.next();
                out.push(format!("D{inner} {}", at(punct.span().start())));
            }
            TokenTree::Punct(punct) => {
                let joint = if punct.spacing() == Spacing::Joint {
                    'j'
                } else {
                    'a'
                };
                out.push(format!(
                    "P{}{joint} {}",
                    punct.as_char(),
                    at(punct.span().start())
                ));
            }
            TokenTree::Group(group) => {
                let d = delim(group.delimiter());
                out.push(format!("O{d} {}", at(group.span_open().start())));
                let close = format!("C{d} {}", at(group.span_close().start()));
                stack.push((
                    group.stream().into_iter().collect::<Vec<_>>().into_iter(),
                    Some(close),
                ));
            }
        }
    }
    out
}

pub(crate) fn facts(file: &syn::File) -> Facts {
    let mut reader = Reader {
        facts: Facts::default(),
        owners: Vec::new(),
        count: 0,
    };
    reader.facts.file_attrs = file.attrs.iter().map(attr).collect();
    reader.visit_file(file);
    reader.facts
}

fn attr(attr: &syn::Attribute) -> String {
    let path = attr
        .path()
        .segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect::<Vec<_>>();
    let meta = match &attr.meta {
        syn::Meta::NameValue(_) if is_doc(attr.pound_token.span) => "doc".to_owned(),
        syn::Meta::NameValue(pair) if cfg!(fuzzing) && is_doc_value(pair) => "doc".to_owned(),
        syn::Meta::Path(_) => "path".to_owned(),
        syn::Meta::List(list) => format!("list {}", at(list.delimiter.span().open().start())),
        syn::Meta::NameValue(pair) => format!("value {}", span(pair.value.span())),
    };
    if meta == "doc" {
        return format!("doc {}", at(attr.pound_token.span.start()));
    }
    format!(
        "{} {meta} {}",
        path.join("::"),
        at(attr.pound_token.span.start())
    )
}

fn is_doc_value(pair: &syn::MetaNameValue) -> bool {
    pair.path.is_ident("doc")
        && matches!(&pair.value, syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(_), attrs }) if attrs.is_empty())
}

struct Reader {
    facts: Facts,
    owners: Vec<usize>,
    count: usize,
}

#[derive(Default)]
struct ItemFacts<'a> {
    kind: &'static str,
    span: Option<Span>,
    attrs: &'a [syn::Attribute],
    public: bool,
    ident: Option<&'a syn::Ident>,
    body: Option<Span>,
    generics: Option<&'a syn::Generics>,
    sig: Option<&'a syn::Signature>,
    abi: Option<&'a syn::Abi>,
    fields: Option<&'a syn::Fields>,
    ty: Option<Span>,
    value: Option<Span>,
    uses: Option<&'a syn::UseTree>,
    trait_path: Option<&'a syn::Path>,
    path: Option<&'a syn::Path>,
}

fn public(vis: &syn::Visibility) -> bool {
    matches!(vis, syn::Visibility::Public(_))
}

fn opt(span: Option<Span>, show: fn(Span) -> String) -> String {
    span.map_or_else(|| "-".to_owned(), show)
}

fn start(span: Span) -> String {
    at(span.start())
}

impl ItemFacts<'_> {
    fn render(&self) -> String {
        let mut out = format!(
            "{} {} ident={} pub={} body={}",
            self.kind,
            opt(self.span, span),
            opt(self.ident.map(syn::Ident::span), start),
            self.public,
            opt(self.body, start),
        );
        let attrs = self.attrs.iter().map(attr).collect::<Vec<_>>();
        let _ = write!(out, " attrs={attrs:?}");
        if let Some(generics) = self.generics {
            let types = generics
                .type_params()
                .map(|param| param.ident.to_string())
                .collect::<Vec<_>>();
            let _ = write!(out, " tparams={types:?} generics={}", generics.params.len());
        }
        if let Some(sig) = self.sig {
            Self::signature(sig, &mut out);
        }
        if let Some(abi) = self.abi {
            let _ = write!(
                out,
                " abi={}",
                opt(abi.name.as_ref().map(syn::LitStr::span), start)
            );
        }
        if let Some(fields) = self.fields {
            fields_facts(fields, &mut out);
        }
        let _ = write!(
            out,
            " ty={} value={}",
            opt(self.ty, span),
            opt(self.value, span)
        );
        if let Some(tree) = self.uses {
            let _ = write!(out, " uses={:?}", flatten_use(tree));
        }
        if let Some(path) = self.trait_path {
            let last = path.segments.last();
            let _ = write!(
                out,
                " trait={} args={}",
                opt(last.map(|segment| segment.ident.span()), start),
                last.is_some_and(|segment| !segment.arguments.is_none()),
            );
        }
        if let Some(path) = self.path {
            let segments = if path.leading_colon.is_some() {
                Vec::new()
            } else {
                path.segments
                    .iter()
                    .map(|segment| segment.ident.to_string())
                    .collect()
            };
            let _ = write!(out, " path={segments:?}");
        }
        out
    }

    fn signature(sig: &syn::Signature, out: &mut String) {
        let _ = write!(
            out,
            " keyword={} abi={} variadic={}",
            start(sig.fn_token.span),
            opt(
                sig.abi
                    .as_ref()
                    .and_then(|abi| abi.name.as_ref())
                    .map(syn::LitStr::span),
                start
            ),
            sig.variadic.is_some(),
        );
        let mut params = Vec::new();
        for input in &sig.inputs {
            params.push(match input {
                syn::FnArg::Receiver(receiver) => match &receiver.kind {
                    syn::ReceiverKind::Typed(_, ty) => format!("self ty={}", span(ty.span())),
                    _ => "self ty=-".to_owned(),
                },
                syn::FnArg::Typed(typed) => {
                    let binding = match &*typed.pat {
                        syn::Pat::Ident(ident) => start(ident.ident.span()),
                        _ => "-".to_owned(),
                    };
                    format!("binding={binding} ty={}", span(typed.ty.span()))
                }
            });
        }
        let output = match &sig.output {
            syn::ReturnType::Default => "-".to_owned(),
            syn::ReturnType::Type(_, ty) => span(ty.span()),
        };
        let _ = write!(out, " params={params:?} output={output}");
    }
}

fn fields_facts(fields: &syn::Fields, out: &mut String) {
    let shape = match fields {
        syn::Fields::Named(_) => "named",
        syn::Fields::Unnamed(_) => "tuple",
        syn::Fields::Unit => "unit",
    };
    let list = fields
        .iter()
        .map(|field| {
            format!(
                "{} {}",
                opt(field.ident.as_ref().map(syn::Ident::span), start),
                span(field.ty.span())
            )
        })
        .collect::<Vec<_>>();
    let _ = write!(out, " shape={shape} fields={list:?}");
}

pub(crate) fn flatten_use(tree: &syn::UseTree) -> Vec<String> {
    let mut entries = Vec::new();
    let mut pending = vec![(Vec::<String>::new(), tree)];
    // Bound: each use-tree node is pushed once.
    while let Some((prefix, tree)) = pending.pop() {
        match tree {
            syn::UseTree::Path(path) => {
                let mut prefix = prefix;
                prefix.push(path.ident.to_string());
                pending.push((prefix, &path.tree));
            }
            syn::UseTree::Name(name) => {
                let mut path = prefix;
                path.push(name.ident.to_string());
                entries.push(format!("{}={}", name.ident, path.join("::")));
            }
            syn::UseTree::Rename(rename) => {
                let mut path = prefix;
                path.push(rename.ident.to_string());
                entries.push(format!("{}={}", rename.rename, path.join("::")));
            }
            syn::UseTree::Glob(_) => entries.push(format!("*={}", prefix.join("::"))),
            syn::UseTree::Group(group) => {
                for item in &group.items {
                    pending.push((prefix.clone(), item));
                }
            }
        }
    }
    entries.sort();
    entries
}

fn item_facts(item: &syn::Item) -> ItemFacts<'_> {
    let mut f = ItemFacts {
        span: Some(item.span()),
        ..ItemFacts::default()
    };
    match item {
        syn::Item::Fn(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("Fn", &i.attrs, public(&i.vis), Some(&i.sig.ident));
            (f.body, f.generics, f.sig) = (
                Some(i.block.brace_token.span.open()),
                Some(&i.sig.generics),
                Some(&i.sig),
            );
        }
        syn::Item::Const(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("Const", &i.attrs, public(&i.vis), Some(&i.ident));
            (f.generics, f.ty, f.value) =
                (Some(&i.generics), Some(i.ty.span()), Some(i.expr.span()));
        }
        syn::Item::Static(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("Static", &i.attrs, public(&i.vis), Some(&i.ident));
            (f.ty, f.value) = (Some(i.ty.span()), Some(i.expr.span()));
        }
        syn::Item::Mod(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("Mod", &i.attrs, public(&i.vis), Some(&i.ident));
            f.body = i.content.as_ref().map(|(brace, _)| brace.span.open());
        }
        syn::Item::Impl(i) => {
            (f.kind, f.attrs, f.generics) = ("Impl", &i.attrs, Some(&i.generics));
            (f.body, f.ty) = (Some(i.brace_token.span.open()), Some(i.self_ty.span()));
            f.trait_path = i.trait_.as_ref().map(|(path, _)| path);
        }
        syn::Item::Trait(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("Trait", &i.attrs, public(&i.vis), Some(&i.ident));
            (f.body, f.generics) = (Some(i.brace_token.span.open()), Some(&i.generics));
        }
        syn::Item::Use(i) => {
            (f.kind, f.attrs, f.public, f.uses) = ("Use", &i.attrs, public(&i.vis), Some(&i.tree));
        }
        syn::Item::Struct(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("Struct", &i.attrs, public(&i.vis), Some(&i.ident));
            (f.generics, f.fields) = (Some(&i.generics), Some(&i.fields));
        }
        syn::Item::Union(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("Union", &i.attrs, public(&i.vis), Some(&i.ident));
            f.generics = Some(&i.generics);
        }
        syn::Item::Enum(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("Enum", &i.attrs, public(&i.vis), Some(&i.ident));
            f.generics = Some(&i.generics);
        }
        syn::Item::Type(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("Type", &i.attrs, public(&i.vis), Some(&i.ident));
            (f.generics, f.ty) = (Some(&i.generics), Some(i.ty.span()));
        }
        syn::Item::Macro(i) => {
            (f.kind, f.attrs, f.ident) = ("Macro", &i.attrs, i.ident.as_ref());
            (f.body, f.path) = (Some(i.mac.delimiter.span().open()), Some(&i.mac.path));
        }
        syn::Item::ExternCrate(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("ExternCrate", &i.attrs, public(&i.vis), Some(&i.ident));
        }
        syn::Item::ForeignMod(i) => {
            (f.kind, f.attrs, f.abi, f.body) = (
                "ForeignMod",
                &i.attrs,
                Some(&i.abi),
                Some(i.brace_token.span.open()),
            );
        }
        _ => f.kind = "Verbatim",
    }
    f
}

fn impl_item_facts(item: &syn::ImplItem) -> ItemFacts<'_> {
    let mut f = ItemFacts {
        span: Some(item.span()),
        ..ItemFacts::default()
    };
    match item {
        syn::ImplItem::Fn(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("ImplFn", &i.attrs, public(&i.vis), Some(&i.sig.ident));
            (f.body, f.generics, f.sig) = (
                Some(i.block.brace_token.span.open()),
                Some(&i.sig.generics),
                Some(&i.sig),
            );
        }
        syn::ImplItem::Const(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("ImplConst", &i.attrs, public(&i.vis), Some(&i.ident));
            (f.generics, f.ty, f.value) =
                (Some(&i.generics), Some(i.ty.span()), Some(i.expr.span()));
        }
        syn::ImplItem::Type(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("ImplType", &i.attrs, public(&i.vis), Some(&i.ident));
            (f.generics, f.ty) = (Some(&i.generics), Some(i.ty.span()));
        }
        syn::ImplItem::Macro(i) => {
            (f.kind, f.attrs) = ("Macro", &i.attrs);
            (f.body, f.path) = (Some(i.mac.delimiter.span().open()), Some(&i.mac.path));
        }
        _ => f.kind = "Verbatim",
    }
    f
}

fn trait_item_facts(item: &syn::TraitItem) -> ItemFacts<'_> {
    let mut f = ItemFacts {
        span: Some(item.span()),
        ..ItemFacts::default()
    };
    match item {
        syn::TraitItem::Fn(i) => {
            (f.kind, f.attrs, f.ident, f.sig) =
                ("TraitFn", &i.attrs, Some(&i.sig.ident), Some(&i.sig));
            f.body = i
                .default
                .as_ref()
                .map(|block| block.brace_token.span.open());
            f.generics = Some(&i.sig.generics);
        }
        syn::TraitItem::Const(i) => {
            (f.kind, f.attrs, f.ident) = ("TraitConst", &i.attrs, Some(&i.ident));
            (f.generics, f.ty) = (Some(&i.generics), Some(i.ty.span()));
            f.value = i.default.as_ref().map(|(_, expr)| expr.span());
        }
        syn::TraitItem::Type(i) => {
            (f.kind, f.attrs, f.ident, f.generics) =
                ("TraitType", &i.attrs, Some(&i.ident), Some(&i.generics));
            f.ty = i.default.as_ref().map(|(_, ty)| ty.span());
        }
        syn::TraitItem::Macro(i) => {
            (f.kind, f.attrs) = ("Macro", &i.attrs);
            (f.body, f.path) = (Some(i.mac.delimiter.span().open()), Some(&i.mac.path));
        }
        _ => f.kind = "Verbatim",
    }
    f
}

fn foreign_item_facts(item: &syn::ForeignItem) -> ItemFacts<'_> {
    let mut f = ItemFacts {
        span: Some(item.span()),
        ..ItemFacts::default()
    };
    match item {
        syn::ForeignItem::Fn(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("ForeignFn", &i.attrs, public(&i.vis), Some(&i.sig.ident));
            (f.generics, f.sig) = (Some(&i.sig.generics), Some(&i.sig));
        }
        syn::ForeignItem::Static(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("ForeignStatic", &i.attrs, public(&i.vis), Some(&i.ident));
            f.ty = Some(i.ty.span());
        }
        syn::ForeignItem::Type(i) => {
            (f.kind, f.attrs, f.public, f.ident) =
                ("ForeignType", &i.attrs, public(&i.vis), Some(&i.ident));
            f.generics = Some(&i.generics);
        }
        syn::ForeignItem::Macro(i) => {
            (f.kind, f.attrs) = ("Macro", &i.attrs);
            (f.body, f.path) = (Some(i.mac.delimiter.span().open()), Some(&i.mac.path));
        }
        _ => f.kind = "Verbatim",
    }
    f
}

fn local_binding(mut expression: &syn::Expr) -> Option<&syn::Ident> {
    // Bound: each pass strips one wrapper from a finite expression.
    loop {
        expression = match expression {
            syn::Expr::Path(path) if path.qself.is_none() => {
                return path.path.get_ident().filter(|ident| *ident != "self");
            }
            syn::Expr::Reference(reference) => &reference.expr,
            syn::Expr::Unary(unary) => &unary.expr,
            syn::Expr::Paren(paren) => &paren.expr,
            _ => return None,
        };
    }
}

impl Reader {
    fn item(&mut self, facts: &ItemFacts<'_>) {
        self.facts.items.push(facts.render());
        self.owners.push(self.count);
        self.count += 1;
    }

    fn node(&mut self, fact: &str) {
        let owner = self
            .owners
            .last()
            .map_or_else(|| "-".to_owned(), ToString::to_string);
        self.facts.nodes.push(format!("{fact} in={owner}"));
    }
}

impl<'ast> Visit<'ast> for Reader {
    fn visit_item(&mut self, node: &'ast syn::Item) {
        self.item(&item_facts(node));
        syn::visit::visit_item(self, node);
        self.owners.pop();
    }

    fn visit_impl_item(&mut self, node: &'ast syn::ImplItem) {
        self.item(&impl_item_facts(node));
        syn::visit::visit_impl_item(self, node);
        self.owners.pop();
    }

    fn visit_trait_item(&mut self, node: &'ast syn::TraitItem) {
        self.item(&trait_item_facts(node));
        syn::visit::visit_trait_item(self, node);
        self.owners.pop();
    }

    fn visit_foreign_item(&mut self, node: &'ast syn::ForeignItem) {
        self.item(&foreign_item_facts(node));
        syn::visit::visit_foreign_item(self, node);
        self.owners.pop();
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        let qself = node.qself.as_ref().map(|qself| span(qself.ty.span()));
        let segments = node
            .path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect::<Vec<_>>();
        let first = node
            .qself
            .as_ref()
            .map_or_else(|| node.path.span(), |qself| qself.lt_token.span);
        self.node(&format!(
            "Path {} qself={} {segments:?}",
            start(first),
            qself.unwrap_or_else(|| "-".to_owned())
        ));
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        let receiver = if matches!(&*node.receiver, syn::Expr::Path(path) if path.path.is_ident("self"))
        {
            "self".to_owned()
        } else {
            local_binding(&node.receiver)
                .map_or_else(|| "other".to_owned(), |ident| start(ident.span()))
        };
        self.node(&format!(
            "Method {} recv={receiver}",
            start(node.method.span())
        ));
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        let segments = node
            .path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect::<Vec<_>>();
        let first = node
            .path
            .segments
            .first()
            .map(|segment| segment.ident.span());
        self.node(&format!(
            "Macro {} {segments:?} open={}",
            opt(first, start),
            start(node.delimiter.span().open())
        ));
        syn::visit::visit_macro(self, node);
    }

    fn visit_expr_loop(&mut self, node: &'ast syn::ExprLoop) {
        self.node(&format!(
            "Loop {} open={}",
            start(node.loop_token.span),
            start(node.body.brace_token.span.open())
        ));
        syn::visit::visit_expr_loop(self, node);
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.node(&format!(
            "While {} open={}",
            start(node.while_token.span),
            start(node.body.brace_token.span.open())
        ));
        syn::visit::visit_expr_while(self, node);
    }

    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        self.node(&format!("PatIdent {}", start(node.ident.span())));
        syn::visit::visit_pat_ident(self, node);
    }

    fn visit_pat_type(&mut self, node: &'ast syn::PatType) {
        let binding = match &*node.pat {
            syn::Pat::Ident(ident) => start(ident.ident.span()),
            _ => "-".to_owned(),
        };
        self.node(&format!(
            "PatType {} binding={binding} ty={}",
            start(node.pat.span()),
            span(node.ty.span())
        ));
        syn::visit::visit_pat_type(self, node);
    }
}
