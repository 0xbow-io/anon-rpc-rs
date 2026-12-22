use std::{fmt::Write as _, ops::Range};

use crate::{
    rust::{
        Delim, Event, Fields, Item, ItemKind, Kind, LitKind, Meta, NodeKind, Parsed, Receiver,
        Syntax, UseEntry,
    },
    rust_cmp::Facts,
};

pub(crate) struct Lines<'a> {
    text: &'a str,
    starts: Vec<usize>,
}

impl<'a> Lines<'a> {
    pub(crate) fn new(text: &'a str) -> Self {
        let bom = if text.starts_with('\u{feff}') {
            '\u{feff}'.len_utf8()
        } else {
            0
        };
        let mut starts = vec![bom];
        starts.extend(text.match_indices('\n').map(|(index, _)| index + 1));
        Self { text, starts }
    }

    pub(crate) fn at(&self, offset: usize) -> String {
        let line = self.starts.partition_point(|&start| start <= offset).max(1);
        let start = self.starts.get(line - 1).copied().unwrap_or(0).min(offset);
        let column = self
            .text
            .get(start..offset)
            .map_or(0, |text| text.chars().count());
        format!("{line}:{column}")
    }
}

struct View<'a> {
    syntax: Syntax<'a>,
    lines: Lines<'a>,
}

impl View<'_> {
    fn start(&self, token: usize) -> String {
        self.syntax
            .tokens
            .get(token)
            .map_or_else(|| "?".to_owned(), |token| self.lines.at(token.start()))
    }

    fn end(&self, token: usize) -> String {
        self.syntax
            .tokens
            .get(token)
            .map_or_else(|| "?".to_owned(), |token| self.lines.at(token.end()))
    }

    fn span(&self, range: &Range<usize>) -> String {
        if range.is_empty() {
            return "-".to_owned();
        }
        format!("{}-{}", self.start(range.start), self.end(range.end - 1))
    }

    fn opt_span(&self, range: Option<&Range<usize>>) -> String {
        range.map_or_else(|| "-".to_owned(), |range| self.span(range))
    }

    fn opt_start(&self, token: Option<usize>) -> String {
        token.map_or_else(|| "-".to_owned(), |token| self.start(token))
    }
}

fn delim(delim: Delim) -> char {
    match delim {
        Delim::Paren => 'p',
        Delim::Bracket => 'k',
        Delim::Brace => 'b',
    }
}

pub(crate) fn tokens(text: &str, parsed: &Parsed) -> Vec<String> {
    let lines = Lines::new(text);
    let mut out = Vec::new();
    for token in &parsed.tokens {
        let position = lines.at(token.start());
        let body = text.get(token.start()..token.end()).unwrap_or("");
        match token.kind {
            Kind::Ident => out.push(format!("I {body} {position}")),
            Kind::Lifetime => {
                out.push(format!("P'j {position}"));
                out.push(format!(
                    "I {} {}",
                    body.get(1..).unwrap_or(""),
                    lines.at(token.start() + 1)
                ));
            }
            Kind::Literal(_) => out.push(format!("L {body} {position}-{}", lines.at(token.end()))),
            Kind::Punct(byte) => {
                let joint = if token.joint { 'j' } else { 'a' };
                out.push(format!("P{}{joint} {position}", char::from(byte)));
            }
            Kind::Open(d) => out.push(format!("O{} {position}", delim(d))),
            Kind::Close(d) => out.push(format!("C{} {position}", delim(d))),
            Kind::Doc { inner } => out.push(format!("D{inner} {position}")),
        }
    }
    out
}

pub(crate) fn facts(text: &str, parsed: &Parsed) -> Facts {
    let view = View {
        syntax: parsed.view(text),
        lines: Lines::new(text),
    };
    let mut facts = Facts {
        file_attrs: parsed
            .file_attrs
            .iter()
            .map(|&attr| attr_fact(&view, attr))
            .collect(),
        ..Facts::default()
    };
    let mut owners = Vec::new();
    let mut count = 0;
    let mut walk = view.syntax.walk();
    // Bound: each event advances the walk through a finite node list.
    while let Some(event) = walk.next_event() {
        match event {
            Event::Enter(node) => {
                if let Some(item) = view.syntax.node_item(node) {
                    facts.items.push(item_fact(&view, item));
                }
                owners.push(count);
                count += 1;
            }
            Event::Exit(_) => {
                owners.pop();
            }
            Event::Leaf(node) => {
                let owner = owners
                    .last()
                    .map_or_else(|| "-".to_owned(), ToString::to_string);
                if let Some(fact) = node_fact(&view, node) {
                    facts.nodes.push(format!("{fact} in={owner}"));
                }
            }
        }
    }
    facts
}

fn attr_fact(view: &View<'_>, attr: usize) -> String {
    let Some(attribute) = view.syntax.attrs.get(attr) else {
        return "?".to_owned();
    };
    let position = view.start(attribute.first);
    let path = attribute
        .path
        .iter()
        .map(|&token| view.syntax.text(token))
        .collect::<Vec<_>>()
        .join("::");
    match &attribute.meta {
        Meta::Doc => format!("doc {position}"),
        Meta::Path => format!("{path} path {position}"),
        Meta::List { open } => format!("{path} list {} {position}", view.start(*open)),
        Meta::NameValue { value }
            if cfg!(fuzzing)
                && path == "doc"
                && value.len() == 1
                && view.syntax.kind(value.start) == Some(Kind::Literal(LitKind::Str)) =>
        {
            format!("doc {position}")
        }
        Meta::NameValue { value } => format!("{path} value {} {position}", view.span(value)),
    }
}

fn kind_name(kind: ItemKind) -> &'static str {
    match kind {
        ItemKind::Fn => "Fn",
        ItemKind::ImplFn => "ImplFn",
        ItemKind::TraitFn => "TraitFn",
        ItemKind::ForeignFn => "ForeignFn",
        ItemKind::Const => "Const",
        ItemKind::ImplConst => "ImplConst",
        ItemKind::TraitConst => "TraitConst",
        ItemKind::Static => "Static",
        ItemKind::ForeignStatic => "ForeignStatic",
        ItemKind::Mod => "Mod",
        ItemKind::Impl => "Impl",
        ItemKind::Trait => "Trait",
        ItemKind::Use => "Use",
        ItemKind::Struct => "Struct",
        ItemKind::Enum => "Enum",
        ItemKind::Union => "Union",
        ItemKind::Type => "Type",
        ItemKind::ImplType => "ImplType",
        ItemKind::TraitType => "TraitType",
        ItemKind::ForeignType => "ForeignType",
        ItemKind::Macro => "Macro",
        ItemKind::ExternCrate => "ExternCrate",
        ItemKind::ForeignMod => "ForeignMod",
    }
}

fn has_generics(kind: ItemKind) -> bool {
    !matches!(
        kind,
        ItemKind::Static
            | ItemKind::ForeignStatic
            | ItemKind::Mod
            | ItemKind::Use
            | ItemKind::Macro
            | ItemKind::ExternCrate
            | ItemKind::ForeignMod
    )
}

fn is_fn(kind: ItemKind) -> bool {
    matches!(
        kind,
        ItemKind::Fn | ItemKind::ImplFn | ItemKind::TraitFn | ItemKind::ForeignFn
    )
}

fn item_fact(view: &View<'_>, item: &Item) -> String {
    let syntax = view.syntax;
    let mut out = format!(
        "{} {}-{} ident={} pub={} body={}",
        kind_name(item.kind),
        view.start(item.first),
        view.end(item.last),
        view.opt_start(item.ident),
        item.public,
        view.opt_start(item.body),
    );
    let attrs = item
        .attrs
        .iter()
        .map(|&attr| attr_fact(view, attr))
        .collect::<Vec<_>>();
    let _ = write!(out, " attrs={attrs:?}");
    if has_generics(item.kind) {
        let types = item
            .type_params
            .iter()
            .map(|&token| syntax.text(token).to_owned())
            .collect::<Vec<_>>();
        let _ = write!(out, " tparams={types:?} generics={}", item.generic_params);
    }
    if is_fn(item.kind) {
        signature(view, item, &mut out);
    }
    if item.kind == ItemKind::ForeignMod {
        let _ = write!(out, " abi={}", view.opt_start(item.abi));
    }
    if item.kind == ItemKind::Struct {
        let shape = match item.shape {
            Fields::Named => "named",
            Fields::Tuple => "tuple",
            Fields::Unit => "unit",
        };
        let list = item
            .fields
            .iter()
            .map(|field| format!("{} {}", view.opt_start(field.ident), view.span(&field.ty)))
            .collect::<Vec<_>>();
        let _ = write!(out, " shape={shape} fields={list:?}");
    }
    let _ = write!(
        out,
        " ty={} value={}",
        view.opt_span(item.ty.as_ref()),
        view.opt_span(item.value.as_ref())
    );
    if item.kind == ItemKind::Use {
        let _ = write!(out, " uses={:?}", uses(syntax, &item.uses));
    }
    if item.kind == ItemKind::Impl && item.trait_last.is_some() {
        let _ = write!(
            out,
            " trait={} args={}",
            view.opt_start(item.trait_last),
            item.trait_args
        );
    }
    if item.kind == ItemKind::Macro {
        let path = item
            .path
            .iter()
            .map(|&token| syntax.text(token).to_owned())
            .collect::<Vec<_>>();
        let _ = write!(out, " path={path:?}");
    }
    out
}

fn signature(view: &View<'_>, item: &Item, out: &mut String) {
    let _ = write!(
        out,
        " keyword={} abi={} variadic={}",
        view.start(item.keyword),
        view.opt_start(item.abi),
        item.variadic,
    );
    let params = item
        .params
        .iter()
        .map(|param| {
            if param.receiver {
                format!("self ty={}", view.span(&param.ty))
            } else {
                format!(
                    "binding={} ty={}",
                    view.opt_start(param.binding),
                    view.span(&param.ty)
                )
            }
        })
        .collect::<Vec<_>>();
    let _ = write!(
        out,
        " params={params:?} output={}",
        view.opt_span(item.output.as_ref())
    );
}

fn uses(syntax: Syntax<'_>, entries: &[UseEntry]) -> Vec<String> {
    let join = |path: &[usize]| {
        path.iter()
            .map(|&token| syntax.text(token))
            .collect::<Vec<_>>()
            .join("::")
    };
    let mut out = entries
        .iter()
        .map(|entry| match entry {
            UseEntry::Name { alias, path } => format!("{}={}", syntax.text(*alias), join(path)),
            UseEntry::Glob { path } => format!("*={}", join(path)),
        })
        .collect::<Vec<_>>();
    out.sort();
    out
}

fn node_fact(view: &View<'_>, node: usize) -> Option<String> {
    let syntax = view.syntax;
    let at = syntax.nodes.get(node)?.at;
    Some(match syntax.node_kind(node)? {
        NodeKind::Item(_) => return None,
        NodeKind::Path { qself, segments } => {
            let names = texts(syntax, syntax.segment_tokens(segments.clone()));
            format!(
                "Path {} qself={} {names:?}",
                view.start(at),
                view.opt_span(qself.as_ref())
            )
        }
        NodeKind::MethodCall { method, receiver } => {
            let receiver = match receiver {
                Receiver::SelfValue => "self".to_owned(),
                Receiver::Local(token) => view.start(*token),
                Receiver::Other => "other".to_owned(),
            };
            format!("Method {} recv={receiver}", view.start(*method))
        }
        NodeKind::Macro { path, open } => {
            let names = texts(syntax, syntax.segment_tokens(path.clone()));
            let first = syntax.segment_tokens(path.clone()).first().copied();
            format!(
                "Macro {} {names:?} open={}",
                view.opt_start(first),
                view.start(*open)
            )
        }
        NodeKind::Loop { keyword, open } => {
            format!("Loop {} open={}", view.start(*keyword), view.start(*open))
        }
        NodeKind::While { keyword, open } => {
            format!("While {} open={}", view.start(*keyword), view.start(*open))
        }
        NodeKind::PatIdent(token) => format!("PatIdent {}", view.start(*token)),
        NodeKind::PatType { binding, ty } => format!(
            "PatType {} binding={} ty={}",
            view.start(at),
            view.opt_start(*binding),
            view.span(ty)
        ),
    })
}

fn texts<'a>(syntax: Syntax<'a>, tokens: &[usize]) -> Vec<&'a str> {
    tokens.iter().map(|&token| syntax.text(token)).collect()
}
