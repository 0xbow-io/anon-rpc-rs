use std::{
    fmt,
    ops::{Deref, Range},
};

mod attr;
mod cursor;
mod expr;
mod item;
mod lex;
mod lit;
mod pat;
mod ty;

pub(crate) use lit::{int_digits, str_value};

const WORK_UNITS_MAX: usize = 2_000_000;

#[derive(Debug)]
pub(crate) struct Error {
    pub(crate) line: usize,
    pub(crate) message: String,
}

impl Error {
    pub(crate) fn at(line: usize, message: &str) -> Self {
        Self {
            line,
            message: message.to_owned(),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "line {}: {}", self.line, self.message)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Delim {
    Paren,
    Bracket,
    Brace,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LitKind {
    Str,
    ByteStr,
    CStr,
    Byte,
    Char,
    Int,
    Float,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Ident,
    Lifetime,
    Literal(LitKind),
    Punct(u8),
    Open(Delim),
    Close(Delim),
    Doc { inner: bool },
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Token {
    pub(crate) kind: Kind,
    pub(crate) joint: bool,
    start_at: u32,
    end_at: u32,
    line_at: u32,
    end_line_at: u32,
    pair_at: u32,
}

fn narrow(value: usize) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}

impl Token {
    fn new(kind: Kind, joint: bool, span: Range<usize>, lines: Range<usize>, pair: usize) -> Self {
        Token {
            kind,
            joint,
            start_at: narrow(span.start),
            end_at: narrow(span.end),
            line_at: narrow(lines.start),
            end_line_at: narrow(lines.end),
            pair_at: narrow(pair),
        }
    }

    pub(crate) fn start(&self) -> usize {
        self.start_at as usize
    }

    pub(crate) fn end(&self) -> usize {
        self.end_at as usize
    }

    pub(crate) fn line(&self) -> usize {
        self.line_at as usize
    }

    pub(crate) fn end_line(&self) -> usize {
        self.end_line_at as usize
    }

    pub(crate) fn pair(&self) -> usize {
        self.pair_at as usize
    }

    fn set_pair(&mut self, pair: usize) {
        self.pair_at = narrow(pair);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Receiver {
    SelfValue,
    Local(usize),
    Other,
}

#[derive(Clone, Debug)]
pub(crate) enum NodeKind {
    Item(usize),
    Path {
        qself: Option<Range<usize>>,
        segments: Range<usize>,
    },
    MethodCall {
        method: usize,
        receiver: Receiver,
    },
    Macro {
        path: Range<usize>,
        open: usize,
    },
    Loop {
        keyword: usize,
        open: usize,
    },
    While {
        keyword: usize,
        open: usize,
    },
    PatIdent(usize),
    PatType {
        binding: Option<usize>,
        ty: Range<usize>,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct Node {
    pub(crate) at: usize,
    pub(crate) end: usize,
    pub(crate) kind: NodeKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ItemKind {
    Fn,
    ImplFn,
    TraitFn,
    ForeignFn,
    Const,
    ImplConst,
    TraitConst,
    Static,
    ForeignStatic,
    Mod,
    Impl,
    Trait,
    Use,
    Struct,
    Enum,
    Union,
    Type,
    ImplType,
    TraitType,
    ForeignType,
    Macro,
    ExternCrate,
    ForeignMod,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Container {
    Module,
    Impl,
    Trait,
    Foreign,
}

#[derive(Clone, Debug)]
pub(crate) struct Param {
    pub(crate) receiver: bool,
    pub(crate) binding: Option<usize>,
    pub(crate) ty: Range<usize>,
}

#[derive(Clone, Debug)]
pub(crate) struct Field {
    pub(crate) ident: Option<usize>,
    pub(crate) ty: Range<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Fields {
    Unit,
    Named,
    Tuple,
}

#[derive(Clone, Debug)]
pub(crate) enum UseEntry {
    Name { alias: usize, path: Vec<usize> },
    Glob { path: Vec<usize> },
}

#[derive(Clone, Debug)]
pub(crate) struct Item {
    pub(crate) kind: ItemKind,
    pub(crate) first: usize,
    pub(crate) last: usize,
    pub(crate) attrs: Vec<usize>,
    pub(crate) public: bool,
    pub(crate) ident: Option<usize>,
    pub(crate) body: Option<usize>,
    pub(crate) type_params: Vec<usize>,
    pub(crate) generic_params: usize,
    pub(crate) abi: Option<usize>,
    pub(crate) variadic: bool,
    pub(crate) params: Vec<Param>,
    pub(crate) output: Option<Range<usize>>,
    pub(crate) shape: Fields,
    pub(crate) fields: Vec<Field>,
    pub(crate) ty: Option<Range<usize>>,
    pub(crate) value: Option<Range<usize>>,
    pub(crate) uses: Vec<UseEntry>,
    pub(crate) trait_last: Option<usize>,
    pub(crate) trait_args: bool,
    pub(crate) keyword: usize,
    pub(crate) path: Vec<usize>,
}

impl Item {
    fn new(kind: ItemKind, first: usize, attrs: Vec<usize>) -> Self {
        Self {
            kind,
            first,
            last: first,
            attrs,
            public: false,
            ident: None,
            body: None,
            type_params: Vec::new(),
            generic_params: 0,
            abi: None,
            variadic: false,
            params: Vec::new(),
            output: None,
            shape: Fields::Unit,
            fields: Vec::new(),
            ty: None,
            value: None,
            uses: Vec::new(),
            trait_last: None,
            trait_args: false,
            keyword: first,
            path: Vec::new(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Meta {
    Path,
    List { open: usize },
    NameValue { value: Range<usize> },
    Doc,
}

#[derive(Clone, Debug)]
pub(crate) struct Attr {
    pub(crate) first: usize,
    pub(crate) path: Vec<usize>,
    pub(crate) meta: Meta,
}

pub(crate) struct Parsed {
    pub(crate) tokens: Vec<Token>,
    pub(crate) nodes: Vec<Node>,
    pub(crate) items: Vec<Item>,
    pub(crate) attrs: Vec<Attr>,
    pub(crate) file_attrs: Vec<usize>,
    pub(crate) segments: Vec<usize>,
}

#[derive(Clone, Copy)]
pub(crate) struct Syntax<'a> {
    pub(crate) text: &'a str,
    parsed: &'a Parsed,
}

impl Deref for Syntax<'_> {
    type Target = Parsed;

    fn deref(&self) -> &Parsed {
        self.parsed
    }
}

impl Parsed {
    pub(crate) fn view<'a>(&'a self, text: &'a str) -> Syntax<'a> {
        Syntax { text, parsed: self }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unit {
    File,
    Items(Container),
    Block,
    BareBlock,
    Args,
    ParenOrTuple,
    ArrayOrRepeat,
    Expr,
    StructLit,
    Arms,
}

#[derive(Clone, Copy, Debug)]
struct Work {
    unit: Unit,
    start: usize,
    end: usize,
    owner: Option<usize>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Cur {
    pub(crate) pos: usize,
    pub(crate) end: usize,
}

struct Parser<'s> {
    text: &'s str,
    tokens: &'s [Token],
    nodes: Vec<Node>,
    items: Vec<Item>,
    attrs: Vec<Attr>,
    file_attrs: Vec<usize>,
    segments: Vec<usize>,
    work: Vec<Work>,
}

pub(crate) fn parse(text: &str) -> Result<Parsed, Error> {
    let tokens = lex::lex(text)?;
    let mut parser = Parser {
        text,
        tokens: &tokens,
        nodes: Vec::new(),
        items: Vec::new(),
        attrs: Vec::new(),
        file_attrs: Vec::new(),
        segments: Vec::new(),
        work: vec![Work {
            unit: Unit::File,
            start: 0,
            end: tokens.len(),
            owner: None,
        }],
    };
    let mut done = 0;
    // Bound: at most WORK_UNITS_MAX units, one per group or file.
    while let Some(work) = parser.work.pop() {
        done += 1;
        if done > WORK_UNITS_MAX {
            return Err(Error::at(0, &format!("more than {WORK_UNITS_MAX} units")));
        }
        parser.unit(work)?;
    }
    let Parser {
        mut nodes,
        items,
        attrs,
        file_attrs,
        segments,
        ..
    } = parser;
    nest(&mut nodes, &items);
    Ok(Parsed {
        tokens,
        nodes,
        items,
        attrs,
        file_attrs,
        segments,
    })
}

fn nest(nodes: &mut [Node], items: &[Item]) {
    let last = |node: &Node| match node.kind {
        NodeKind::Item(item) => items.get(item).map_or(node.at, |item| item.last),
        _ => node.at,
    };
    nodes.sort_by_key(|node| {
        let leaf = !matches!(node.kind, NodeKind::Item(_));
        (node.at, leaf, usize::MAX - last(node))
    });
    let mut open: Vec<(usize, usize)> = Vec::new();
    for index in 0..nodes.len() {
        let Some(node) = nodes.get(index) else {
            break;
        };
        let (at, until) = (node.at, last(node));
        // Bound: each open item is popped once.
        while open.last().is_some_and(|&(_, last)| last < at) {
            if let Some((start, _)) = open.pop()
                && let Some(item) = nodes.get_mut(start)
            {
                item.end = index;
            }
        }
        if let Some(node) = nodes.get_mut(index) {
            node.end = index + 1;
        }
        if matches!(
            nodes.get(index),
            Some(Node {
                kind: NodeKind::Item(_),
                ..
            })
        ) {
            open.push((index, until));
        }
    }
    let count = nodes.len();
    for (start, _) in open {
        if let Some(item) = nodes.get_mut(start) {
            item.end = count;
        }
    }
}

impl Parser<'_> {
    fn unit(&mut self, work: Work) -> Result<(), Error> {
        let mut c = Cur {
            pos: work.start,
            end: work.end,
        };
        match work.unit {
            Unit::File => {
                let inner = self.inner_attrs(&mut c)?;
                self.file_attrs = inner;
                self.items_until_end(&mut c, Container::Module)
            }
            Unit::Items(container) => {
                let inner = self.inner_attrs(&mut c)?;
                self.add_inner(work.owner, inner);
                self.items_until_end(&mut c, container)
            }
            Unit::Block => {
                let inner = self.inner_attrs(&mut c)?;
                self.add_inner(work.owner, inner);
                self.block_statements(&mut c)
            }
            Unit::BareBlock => self.block_statements(&mut c),
            Unit::Args => self.comma_exprs(&mut c),
            Unit::ParenOrTuple => self.paren_or_tuple(&mut c),
            Unit::ArrayOrRepeat => self.array_or_repeat(&mut c),
            Unit::Expr => self.whole_expr(&mut c),
            Unit::StructLit => self.struct_fields(&mut c),
            Unit::Arms => {
                self.inner_attrs(&mut c)?;
                self.match_arms(&mut c)
            }
        }
    }

    fn add_inner(&mut self, owner: Option<usize>, inner: Vec<usize>) {
        if let Some(item) = owner.and_then(|owner| self.items.get_mut(owner)) {
            item.attrs.extend(inner);
        }
    }

    fn queue(&mut self, unit: Unit, open: usize, owner: Option<usize>) {
        let close = self.tokens.get(open).map_or(open, Token::pair);
        self.work.push(Work {
            unit,
            start: open + 1,
            end: close,
            owner,
        });
    }

    fn queue_range(&mut self, unit: Unit, range: Range<usize>) {
        self.work.push(Work {
            unit,
            start: range.start,
            end: range.end,
            owner: None,
        });
    }

    fn node(&mut self, at: usize, kind: NodeKind) {
        self.nodes.push(Node { at, end: 0, kind });
    }

    fn macro_node(&mut self, path: &[usize], open: usize) {
        let start = self.segments.len();
        self.segments.extend(path);
        let at = path.first().copied().unwrap_or(open);
        self.node(
            at,
            NodeKind::Macro {
                path: start..self.segments.len(),
                open,
            },
        );
    }

    fn path_node(&mut self, at: usize, path: ty::PathInfo) {
        let start = self.segments.len();
        self.segments.extend(&path.segments);
        self.node(
            at,
            NodeKind::Path {
                qself: path.qself,
                segments: start..self.segments.len(),
            },
        );
    }
}

impl<'s> Syntax<'s> {
    pub(crate) fn text(&self, token: usize) -> &'s str {
        self.full_text(token)
    }

    pub(crate) fn line(&self, token: usize) -> usize {
        self.tokens.get(token).map_or(0, Token::line)
    }

    pub(crate) fn name(&self, token: usize) -> &'s str {
        let text = self.full_text(token);
        text.strip_prefix('\'').unwrap_or(text)
    }

    pub(crate) fn attr_name(&self, attr: usize) -> Option<&'s str> {
        let attr = self.parsed.attrs.get(attr)?;
        if attr.meta == Meta::Doc {
            return Some("doc");
        }
        match attr.path.as_slice() {
            [segment] => Some(self.full_text(*segment)),
            _ => None,
        }
    }
}

pub(crate) struct Trees<'s> {
    tokens: &'s [Token],
    pos: usize,
    end: usize,
}

impl Iterator for Trees<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.pos >= self.end {
            return None;
        }
        let at = self.pos;
        self.pos = match self.tokens.get(at) {
            Some(token) if matches!(token.kind, Kind::Open(_)) => token.pair() + 1,
            _ => at + 1,
        };
        Some(at)
    }
}

impl Syntax<'_> {
    pub(crate) fn kind(&self, token: usize) -> Option<Kind> {
        self.tokens.get(token).map(|token| token.kind)
    }

    pub(crate) fn trees(&self, range: Range<usize>) -> Trees<'_> {
        Trees {
            tokens: &self.tokens,
            pos: range.start,
            end: range.end.min(self.tokens.len()),
        }
    }

    pub(crate) fn group(&self, open: usize) -> Range<usize> {
        let close = self.tokens.get(open).map_or(open, Token::pair);
        open + 1..close
    }

    pub(crate) fn is_ident(&self, token: usize, word: &str) -> bool {
        self.kind(token) == Some(Kind::Ident) && self.text(token) == word
    }

    pub(crate) fn attr_is(&self, attr: usize, name: &str) -> bool {
        self.attr_name(attr) == Some(name)
    }

    pub(crate) fn attr_list(&self, attr: usize) -> Option<Range<usize>> {
        match self.attrs.get(attr)?.meta {
            Meta::List { open } => Some(self.group(open)),
            _ => None,
        }
    }

    pub(crate) fn children(&self, parent: Option<usize>) -> Vec<usize> {
        let (mut index, end) = match parent {
            Some(node) => (
                node + 1,
                self.nodes.get(node).map_or(node + 1, |node| node.end),
            ),
            None => (0, self.nodes.len()),
        };
        let mut found = Vec::new();
        // Bound: each pass skips one subtree of a finite node list.
        while let Some(node) = self.nodes.get(index).filter(|_| index < end) {
            found.push(index);
            index = node.end.max(index + 1);
        }
        found
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Event {
    Enter(usize),
    Exit(usize),
    Leaf(usize),
}

pub(crate) struct Walk<'s> {
    nodes: &'s [Node],
    index: usize,
    open: Vec<(usize, usize)>,
}

impl Walk<'_> {
    pub(crate) fn next_event(&mut self) -> Option<Event> {
        if let Some(&(node, end)) = self.open.last()
            && self.index >= end
        {
            self.open.pop();
            return Some(Event::Exit(node));
        }
        let index = self.index;
        let node = self.nodes.get(index)?;
        self.index += 1;
        if matches!(node.kind, NodeKind::Item(_)) {
            self.open.push((index, node.end));
            return Some(Event::Enter(index));
        }
        Some(Event::Leaf(index))
    }

    pub(crate) fn skip(&mut self) {
        if let Some((_, end)) = self.open.pop() {
            self.index = end;
        }
    }
}

impl<'s> Syntax<'s> {
    pub(crate) fn walk(&self) -> Walk<'s> {
        Walk {
            nodes: &self.parsed.nodes,
            index: 0,
            open: Vec::new(),
        }
    }

    pub(crate) fn node_item(&self, node: usize) -> Option<&'s Item> {
        match self.parsed.nodes.get(node)?.kind {
            NodeKind::Item(item) => self.parsed.items.get(item),
            _ => None,
        }
    }

    pub(crate) fn node_kind(&self, node: usize) -> Option<&'s NodeKind> {
        self.parsed.nodes.get(node).map(|node| &node.kind)
    }

    pub(crate) fn segment_tokens(&self, range: Range<usize>) -> &'s [usize] {
        self.parsed.segments.get(range).unwrap_or_default()
    }
}

impl Syntax<'_> {
    pub(crate) fn close(&self, open: usize) -> usize {
        self.tokens.get(open).map_or(open, Token::pair)
    }
}

impl<'s> Syntax<'s> {
    pub(crate) fn macro_bodies(&self, range: Range<usize>) -> Vec<Range<usize>> {
        let first = self
            .parsed
            .nodes
            .partition_point(|node| node.at < range.start);
        self.parsed
            .nodes
            .get(first..)
            .unwrap_or_default()
            .iter()
            .take_while(|node| node.at < range.end)
            .filter_map(|node| match node.kind {
                NodeKind::Macro { open, .. } => Some(self.group(open)),
                _ => None,
            })
            .collect()
    }

    pub(crate) fn type_name(&self, range: Range<usize>) -> Option<&'s str> {
        let mut at = range.start;
        // Bound: each pass consumes a reference prefix of a finite range.
        while at < range.end && self.kind(at) == Some(Kind::Punct(b'&')) {
            at += 1;
            if self.kind(at) == Some(Kind::Lifetime) {
                at += 1;
            }
            if self.is_ident(at, "mut") {
                at += 1;
            }
        }
        let path_start = matches!(self.kind(at), Some(Kind::Ident | Kind::Punct(b':' | b'<')))
            && !["dyn", "impl", "fn", "unsafe", "extern", "for", "_"]
                .iter()
                .any(|word| self.is_ident(at, word));
        if at >= range.end || !path_start {
            return None;
        }
        let mut depth = 0usize;
        let mut last = None;
        for token in self.trees(at..range.end) {
            match self.kind(token) {
                Some(Kind::Punct(b'<')) => depth += 1,
                Some(Kind::Punct(b'>')) => depth = depth.saturating_sub(1),
                Some(Kind::Punct(b'+' | b'!')) if depth == 0 => return None,
                Some(Kind::Ident) if depth == 0 => last = Some(token),
                _ => {}
            }
        }
        last.map(|token| self.full_text(token))
    }

    fn full_text(&self, token: usize) -> &'s str {
        self.parsed
            .tokens
            .get(token)
            .and_then(|token| self.text.get(token.start()..token.end()))
            .unwrap_or("")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Tree {
    Ident(usize),
    Punct(usize, u8),
    Literal(usize),
    Group(usize),
    Doc(usize),
}

impl Syntax<'_> {
    pub(crate) fn stream(&self, range: Range<usize>) -> Vec<Tree> {
        let mut trees = Vec::new();
        for token in self.trees(range) {
            match self.kind(token) {
                Some(Kind::Ident) => trees.push(Tree::Ident(token)),
                Some(Kind::Lifetime) => {
                    trees.extend([Tree::Punct(token, b'\''), Tree::Ident(token)]);
                }
                Some(Kind::Punct(byte)) => trees.push(Tree::Punct(token, byte)),
                Some(Kind::Open(_)) => trees.push(Tree::Group(token)),
                Some(Kind::Doc { inner }) => {
                    trees.push(Tree::Punct(token, b'#'));
                    if inner {
                        trees.push(Tree::Punct(token, b'!'));
                    }
                    trees.push(Tree::Doc(token));
                }
                Some(Kind::Literal(_) | Kind::Close(_)) | None => trees.push(Tree::Literal(token)),
            }
        }
        trees
    }

    pub(crate) fn all(&self) -> Range<usize> {
        0..self.tokens.len()
    }
}

impl Syntax<'_> {
    pub(crate) fn doc_value(&self, attr: usize) -> Option<String> {
        let attribute = self.attrs.get(attr)?;
        match &attribute.meta {
            Meta::Doc => {
                let text = self.text(attribute.first);
                let body = if text.starts_with("//") {
                    text.get(3..)?
                } else {
                    text.get(3..text.len().checked_sub(2)?)?
                };
                Some(body.to_owned())
            }
            Meta::NameValue { value } if self.attr_is(attr, "doc") => {
                let literal =
                    value.len() == 1 && self.kind(value.start) == Some(Kind::Literal(LitKind::Str));
                if literal {
                    str_value(self.text(value.start))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}
