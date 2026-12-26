use std::collections::{BTreeMap, BTreeSet};

use std::ops::Range;

use super::super::cfg::skipped;
use crate::rust::{Delim, Event, Item, ItemKind, Kind, NodeKind, Receiver, Syntax, Tree, UseEntry};

pub(crate) struct Function {
    pub(crate) file: String,
    pub(crate) line: usize,
    pub(crate) module: Vec<String>,
    pub(crate) owner: Option<String>,
    pub(crate) trait_name: Option<String>,
    pub(crate) generic_owner: bool,
    pub(crate) generic_trait: bool,
    pub(crate) name: String,
    pub(crate) calls: Vec<Call>,
    bindings: BTreeSet<String>,
    owner_bindings: BTreeSet<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Call {
    Path(Vec<String>),
    SelfMethod(String),
    LocalMethod { receiver: String, method: String },
}

#[derive(Default)]
pub(crate) struct Imports {
    pub(crate) names: BTreeMap<String, Vec<String>>,
    pub(crate) globs: Vec<Vec<String>>,
}

#[derive(Default)]
pub(crate) struct FileGraph {
    pub(crate) functions: Vec<Function>,
    pub(crate) imports: BTreeMap<Vec<String>, Imports>,
    pub(crate) skipped_modules: Vec<Vec<String>>,
}

pub(crate) fn read_file(file: &str, module: Vec<String>, syntax: Syntax<'_>) -> FileGraph {
    let mut reader = Reader {
        file: file.to_owned(),
        module,
        owner: None,
        trait_name: None,
        generic_owner: false,
        generic_trait: false,
        open: Vec::new(),
        saved: Vec::new(),
        graph: FileGraph::default(),
    };
    let mut walk = syntax.walk();
    // Bound: each event advances the walk through a finite node list.
    while let Some(event) = walk.next_event() {
        match event {
            Event::Enter(node) => {
                if let Some(item) = syntax.node_item(node)
                    && !reader.enter(syntax, node, item)
                {
                    walk.skip();
                }
            }
            Event::Exit(node) => reader.exit(node),
            Event::Leaf(node) => reader.leaf(syntax, node),
        }
    }
    reader.graph
}

struct Saved {
    node: usize,
    function: bool,
    module: bool,
    context: Option<Context>,
}

struct Context {
    owner: Option<String>,
    trait_name: Option<String>,
    generic_owner: bool,
    generic_trait: bool,
}

struct Reader {
    file: String,
    module: Vec<String>,
    owner: Option<String>,
    trait_name: Option<String>,
    generic_owner: bool,
    generic_trait: bool,
    open: Vec<usize>,
    saved: Vec<Saved>,
    graph: FileGraph,
}

impl Reader {
    fn open_function(&mut self, syntax: Syntax<'_>, ident: Option<usize>) {
        let ident = ident.unwrap_or_default();
        self.graph.functions.push(Function {
            file: self.file.clone(),
            line: syntax.line(ident),
            module: self.module.clone(),
            owner: self.owner.clone(),
            trait_name: self.trait_name.clone(),
            generic_owner: self.generic_owner,
            generic_trait: self.generic_trait,
            name: syntax.text(ident).to_owned(),
            calls: Vec::new(),
            bindings: BTreeSet::new(),
            owner_bindings: BTreeSet::new(),
        });
        self.open.push(self.graph.functions.len() - 1);
    }

    fn close_function(&mut self) {
        let Some(function) = self
            .open
            .pop()
            .and_then(|index| self.graph.functions.get_mut(index))
        else {
            return;
        };
        let (bindings, owner_bindings) = (&function.bindings, &function.owner_bindings);
        function.calls.retain(|call| match call {
            Call::Path(segments) => {
                !matches!(segments.as_slice(), [name] if bindings.contains(name))
            }
            Call::SelfMethod(_) => true,
            Call::LocalMethod { receiver, .. } => owner_bindings.contains(receiver),
        });
    }

    fn current(&mut self) -> Option<&mut Function> {
        let index = *self.open.last()?;
        self.graph.functions.get_mut(index)
    }

    fn record(&mut self, call: Call) {
        if let Some(function) = self.current() {
            function.calls.push(call);
        }
    }

    fn imports(&mut self) -> &mut Imports {
        self.graph.imports.entry(self.module.clone()).or_default()
    }

    fn take_context(&mut self) -> Context {
        Context {
            owner: self.owner.take(),
            trait_name: self.trait_name.take(),
            generic_owner: std::mem::take(&mut self.generic_owner),
            generic_trait: std::mem::take(&mut self.generic_trait),
        }
    }

    fn enter(&mut self, syntax: Syntax<'_>, node: usize, item: &Item) -> bool {
        let guarded = matches!(
            item.kind,
            ItemKind::Mod
                | ItemKind::Fn
                | ItemKind::Impl
                | ItemKind::ImplFn
                | ItemKind::Trait
                | ItemKind::TraitFn
                | ItemKind::Use
        );
        if guarded && skipped(&syntax, &item.attrs) {
            if item.kind == ItemKind::Mod && item.body.is_none() {
                let mut module = self.module.clone();
                module.push(item.ident.map_or("", |ident| syntax.text(ident)).to_owned());
                self.graph.skipped_modules.push(module);
            }
            return false;
        }
        match item.kind {
            ItemKind::Mod => self.enter_mod(syntax, node, item),
            ItemKind::Fn => {
                let context = Some(self.take_context());
                self.open_function(syntax, item.ident);
                self.saved.push(Saved {
                    node,
                    function: true,
                    module: false,
                    context,
                });
                true
            }
            ItemKind::ImplFn => self.enter_method(syntax, node, item, true),
            ItemKind::TraitFn => self.enter_method(syntax, node, item, item.body.is_some()),
            ItemKind::Impl => self.enter_impl(syntax, node, item),
            ItemKind::Trait => self.enter_trait(syntax, node, item),
            ItemKind::Use => {
                self.use_item(syntax, item);
                false
            }
            _ => true,
        }
    }

    fn enter_mod(&mut self, syntax: Syntax<'_>, node: usize, item: &Item) -> bool {
        if item.body.is_none() {
            return false;
        }
        self.module
            .push(item.ident.map_or("", |ident| syntax.text(ident)).to_owned());
        self.saved.push(Saved {
            node,
            function: false,
            module: true,
            context: None,
        });
        true
    }

    fn enter_method(&mut self, syntax: Syntax<'_>, node: usize, item: &Item, body: bool) -> bool {
        if !body {
            return false;
        }
        self.open_function(syntax, item.ident);
        self.saved.push(Saved {
            node,
            function: true,
            module: false,
            context: None,
        });
        true
    }

    fn enter_impl(&mut self, syntax: Syntax<'_>, node: usize, item: &Item) -> bool {
        let saved = Context {
            owner: self.owner.take(),
            trait_name: self.trait_name.take(),
            generic_owner: self.generic_owner,
            generic_trait: self.generic_trait,
        };
        let self_ty = item.ty.clone().unwrap_or_default();
        self.owner = syntax.type_name(self_ty.clone()).map(str::to_owned);
        self.trait_name = item.trait_last.map(|token| syntax.text(token).to_owned());
        let parameters = item
            .type_params
            .iter()
            .map(|&token| syntax.text(token).to_owned())
            .collect::<Vec<_>>();
        self.generic_owner = names_any(syntax, self_ty, &parameters);
        self.generic_trait = item.trait_args;
        self.saved.push(Saved {
            node,
            function: false,
            module: false,
            context: Some(saved),
        });
        true
    }

    fn enter_trait(&mut self, syntax: Syntax<'_>, node: usize, item: &Item) -> bool {
        let saved = Context {
            owner: self.owner.take(),
            trait_name: self.trait_name.take(),
            generic_owner: self.generic_owner,
            generic_trait: self.generic_trait,
        };
        let name = item.ident.map(|ident| syntax.text(ident).to_owned());
        self.owner.clone_from(&name);
        self.trait_name = name;
        self.generic_owner = false;
        self.saved.push(Saved {
            node,
            function: false,
            module: false,
            context: Some(saved),
        });
        true
    }

    fn exit(&mut self, node: usize) {
        if self.saved.last().is_none_or(|saved| saved.node != node) {
            return;
        }
        let Some(saved) = self.saved.pop() else {
            return;
        };
        if saved.function {
            self.close_function();
        }
        if saved.module {
            self.module.pop();
        }
        if let Some(context) = saved.context {
            self.owner = context.owner;
            self.trait_name = context.trait_name;
            self.generic_owner = context.generic_owner;
            self.generic_trait = context.generic_trait;
        }
    }

    fn use_item(&mut self, syntax: Syntax<'_>, item: &Item) {
        let mut imports = Imports::default();
        for entry in &item.uses {
            let texts = |path: &[usize]| {
                path.iter()
                    .map(|&token| syntax.text(token).to_owned())
                    .collect::<Vec<_>>()
            };
            match entry {
                UseEntry::Name { alias, path } => {
                    imports
                        .names
                        .insert(syntax.text(*alias).to_owned(), texts(path));
                }
                UseEntry::Glob { path } => imports.globs.push(texts(path)),
            }
        }
        let scope = self.imports();
        scope.names.extend(imports.names);
        scope.globs.extend(imports.globs);
    }

    fn leaf(&mut self, syntax: Syntax<'_>, node: usize) {
        match syntax.node_kind(node) {
            Some(NodeKind::Path { qself, segments }) => {
                let mut names = Vec::new();
                if let Some(name) = qself.clone().and_then(|range| syntax.type_name(range)) {
                    names.push(name.to_owned());
                }
                names.extend(
                    syntax
                        .segment_tokens(segments.clone())
                        .iter()
                        .map(|&token| syntax.text(token).to_owned()),
                );
                self.record(Call::Path(names));
            }
            Some(&NodeKind::MethodCall { method, receiver }) => {
                let method = syntax.text(method).to_owned();
                match receiver {
                    Receiver::SelfValue => self.record(Call::SelfMethod(method)),
                    Receiver::Local(token) => self.record(Call::LocalMethod {
                        receiver: syntax.text(token).to_owned(),
                        method,
                    }),
                    Receiver::Other => {}
                }
            }
            Some(&NodeKind::PatIdent(token)) => {
                if let Some(function) = self.current() {
                    function.bindings.insert(syntax.text(token).to_owned());
                }
            }
            Some(NodeKind::PatType { binding, ty }) => self.pat_type(syntax, *binding, ty.clone()),
            Some(&NodeKind::Macro { open, .. }) if !self.open.is_empty() => {
                for call in macro_calls(syntax, open) {
                    self.record(call);
                }
            }
            _ => {}
        }
    }

    fn pat_type(&mut self, syntax: Syntax<'_>, binding: Option<usize>, ty: Range<usize>) {
        let Some(binding) = binding.filter(|_| !self.open.is_empty()) else {
            return;
        };
        let parameters = self
            .owner
            .iter()
            .cloned()
            .chain(["Self".to_owned()])
            .collect::<Vec<_>>();
        if names_any(syntax, ty, &parameters)
            && let Some(function) = self.current()
        {
            function
                .owner_bindings
                .insert(syntax.text(binding).to_owned());
        }
    }
}

fn names_any(syntax: Syntax<'_>, ty: Range<usize>, names: &[String]) -> bool {
    let unvisited = syntax.macro_bodies(ty.clone());
    ty.into_iter().any(|token| {
        matches!(syntax.kind(token), Some(Kind::Ident | Kind::Lifetime))
            && names.iter().any(|name| name == syntax.name(token))
            && !unvisited.iter().any(|range| range.contains(&token))
    })
}

fn macro_calls(syntax: Syntax<'_>, open: usize) -> Vec<Call> {
    let mut calls = Vec::new();
    let mut streams = vec![syntax.group(open)];
    // Bound: each group's stream is pushed once, and a macro call holds finitely many.
    while let Some(range) = streams.pop() {
        let trees = syntax.stream(range);
        for (index, tree) in trees.iter().enumerate() {
            let Tree::Group(group) = *tree else {
                continue;
            };
            streams.push(syntax.group(group));
            if syntax.kind(group) != Some(Kind::Open(Delim::Paren)) || index == 0 {
                continue;
            }
            if let Some(call) = trees
                .get(..index)
                .and_then(|before| macro_call_before(syntax, before))
            {
                calls.push(call);
            }
        }
    }
    calls
}

fn macro_call_before(syntax: Syntax<'_>, before: &[Tree]) -> Option<Call> {
    let (Tree::Ident(name), rest) = before.split_last()? else {
        return None;
    };
    let name = syntax.name(*name).to_owned();
    if matches!(
        name.as_str(),
        "if" | "while" | "match" | "return" | "in" | "for" | "let" | "move"
    ) {
        return None;
    }
    if let Some((Tree::Punct(_, b'.'), rest)) = rest.split_last() {
        return match rest.last() {
            Some(Tree::Ident(receiver)) if syntax.name(*receiver) == "self" => {
                Some(Call::SelfMethod(name))
            }
            Some(Tree::Ident(receiver))
                if !matches!(rest.iter().rev().nth(1), Some(Tree::Punct(_, b'.'))) =>
            {
                Some(Call::LocalMethod {
                    receiver: syntax.name(*receiver).to_owned(),
                    method: name,
                })
            }
            _ => None,
        };
    }
    let mut segments = vec![name];
    let mut rest = rest;
    // Bound: each pass drops one path segment from `rest`.
    while let [
        head @ ..,
        Tree::Ident(segment),
        Tree::Punct(_, b':'),
        Tree::Punct(_, b':'),
    ] = rest
    {
        segments.insert(0, syntax.name(*segment).to_owned());
        rest = head;
    }
    Some(Call::Path(segments))
}
