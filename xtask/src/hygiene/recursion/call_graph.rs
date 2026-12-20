use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use syn::visit::Visit;

use super::super::cfg::skipped;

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

pub(crate) fn read_file(file: &str, module: Vec<String>, syntax: &syn::File) -> FileGraph {
    let mut reader = Reader {
        file: file.to_owned(),
        module,
        owner: None,
        trait_name: None,
        generic_owner: false,
        generic_trait: false,
        open: Vec::new(),
        graph: FileGraph::default(),
    };
    reader.visit_file(syntax);
    reader.graph
}

struct Reader {
    file: String,
    module: Vec<String>,
    owner: Option<String>,
    trait_name: Option<String>,
    generic_owner: bool,
    generic_trait: bool,
    open: Vec<usize>,
    graph: FileGraph,
}

impl Reader {
    fn open_function(&mut self, ident: &syn::Ident) {
        self.graph.functions.push(Function {
            file: self.file.clone(),
            line: ident.span().start().line,
            module: self.module.clone(),
            owner: self.owner.clone(),
            trait_name: self.trait_name.clone(),
            generic_owner: self.generic_owner,
            generic_trait: self.generic_trait,
            name: ident.to_string(),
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
}

fn type_name(mut ty: &syn::Type) -> Option<String> {
    // Bound: each pass strips one reference from a finite type.
    while let syn::Type::Reference(reference) = ty {
        ty = &reference.elem;
    }
    let syn::Type::Path(path) = ty else {
        return None;
    };
    path.path
        .segments
        .last()
        .map(|segment| segment.ident.to_string())
}

fn names_type_parameter(generics: &syn::Generics, ty: &syn::Type) -> bool {
    let mut finder = ParameterFinder {
        parameters: generics
            .type_params()
            .map(|parameter| parameter.ident.to_string())
            .collect(),
        found: false,
    };
    finder.visit_type(ty);
    finder.found
}

struct ParameterFinder {
    parameters: Vec<String>,
    found: bool,
}

impl<'ast> Visit<'ast> for ParameterFinder {
    fn visit_ident(&mut self, ident: &'ast proc_macro2::Ident) {
        self.found |= self.parameters.iter().any(|parameter| ident == parameter);
    }
}

fn flatten_use(tree: &syn::UseTree, imports: &mut Imports) {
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
                imports.names.insert(name.ident.to_string(), path);
            }
            syn::UseTree::Rename(rename) => {
                let mut path = prefix;
                path.push(rename.ident.to_string());
                imports.names.insert(rename.rename.to_string(), path);
            }
            syn::UseTree::Glob(_) => imports.globs.push(prefix),
            syn::UseTree::Group(group) => {
                for item in &group.items {
                    pending.push((prefix.clone(), item));
                }
            }
        }
    }
}

fn local_binding(mut expression: &syn::Expr) -> Option<String> {
    // Bound: each pass strips one wrapper from a finite expression.
    loop {
        expression = match expression {
            syn::Expr::Path(path) if path.qself.is_none() => {
                return path
                    .path
                    .get_ident()
                    .filter(|ident| *ident != "self")
                    .map(ToString::to_string);
            }
            syn::Expr::Reference(reference) => &reference.expr,
            syn::Expr::Unary(unary) => &unary.expr,
            syn::Expr::Paren(paren) => &paren.expr,
            _ => return None,
        };
    }
}

fn is_self(expression: &syn::Expr) -> bool {
    matches!(expression, syn::Expr::Path(path) if path.path.is_ident("self"))
}

impl<'ast> Visit<'ast> for Reader {
    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        if skipped(&node.attrs) {
            if node.content.is_none() {
                let mut module = self.module.clone();
                module.push(node.ident.to_string());
                self.graph.skipped_modules.push(module);
            }
            return;
        }
        if node.content.is_some() {
            self.module.push(node.ident.to_string());
            syn::visit::visit_item_mod(self, node);
            self.module.pop();
        }
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        if skipped(&node.attrs) {
            return;
        }
        let (owner, trait_name) = (self.owner.take(), self.trait_name.take());
        let generic_owner = std::mem::take(&mut self.generic_owner);
        let generic_trait = std::mem::take(&mut self.generic_trait);
        self.open_function(&node.sig.ident);
        syn::visit::visit_item_fn(self, node);
        self.close_function();
        (self.owner, self.trait_name, self.generic_owner) = (owner, trait_name, generic_owner);
        self.generic_trait = generic_trait;
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if skipped(&node.attrs) {
            return;
        }
        let saved = (
            self.owner.take(),
            self.trait_name.take(),
            self.generic_owner,
        );
        self.owner = type_name(&node.self_ty);
        self.trait_name = node.trait_.as_ref().and_then(|(path, _)| {
            path.segments
                .last()
                .map(|segment| segment.ident.to_string())
        });
        self.generic_owner = names_type_parameter(&node.generics, &node.self_ty);
        let generic_trait = std::mem::replace(
            &mut self.generic_trait,
            node.trait_.as_ref().is_some_and(|(path, _)| {
                path.segments
                    .last()
                    .is_some_and(|segment| !segment.arguments.is_none())
            }),
        );
        syn::visit::visit_item_impl(self, node);
        (self.owner, self.trait_name, self.generic_owner) = saved;
        self.generic_trait = generic_trait;
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if skipped(&node.attrs) {
            return;
        }
        self.open_function(&node.sig.ident);
        syn::visit::visit_impl_item_fn(self, node);
        self.close_function();
    }

    fn visit_item_trait(&mut self, node: &'ast syn::ItemTrait) {
        if skipped(&node.attrs) {
            return;
        }
        let saved = (
            self.owner.take(),
            self.trait_name.take(),
            self.generic_owner,
        );
        self.owner = Some(node.ident.to_string());
        self.trait_name = Some(node.ident.to_string());
        self.generic_owner = false;
        syn::visit::visit_item_trait(self, node);
        (self.owner, self.trait_name, self.generic_owner) = saved;
    }

    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        if skipped(&node.attrs) || node.default.is_none() {
            return;
        }
        self.open_function(&node.sig.ident);
        syn::visit::visit_trait_item_fn(self, node);
        self.close_function();
    }

    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        if skipped(&node.attrs) {
            return;
        }
        let mut imports = Imports::default();
        flatten_use(&node.tree, &mut imports);
        let scope = self.imports();
        scope.names.extend(imports.names);
        scope.globs.extend(imports.globs);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        let mut segments = Vec::new();
        if let Some(qself) = &node.qself
            && let Some(name) = type_name(&qself.ty)
        {
            segments.push(name);
        }
        segments.extend(
            node.path
                .segments
                .iter()
                .skip(node.qself.as_ref().map_or(0, |qself| qself.position))
                .map(|segment| segment.ident.to_string()),
        );
        self.record(Call::Path(segments));
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        let method = node.method.to_string();
        if is_self(&node.receiver) {
            self.record(Call::SelfMethod(method));
        } else if let Some(receiver) = local_binding(&node.receiver) {
            self.record(Call::LocalMethod { receiver, method });
        }
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        if let Some(function) = self.current() {
            function.bindings.insert(node.ident.to_string());
        }
        syn::visit::visit_pat_ident(self, node);
    }

    fn visit_pat_type(&mut self, node: &'ast syn::PatType) {
        if let (false, syn::Pat::Ident(binding)) = (self.open.is_empty(), node.pat.as_ref()) {
            let mut finder = ParameterFinder {
                parameters: self
                    .owner
                    .iter()
                    .cloned()
                    .chain(["Self".to_owned()])
                    .collect(),
                found: false,
            };
            finder.visit_type(&node.ty);
            if finder.found
                && let Some(function) = self.current()
            {
                function.owner_bindings.insert(binding.ident.to_string());
            }
        }
        syn::visit::visit_pat_type(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if !self.open.is_empty() {
            for call in macro_calls(node.tokens.clone()) {
                self.record(call);
            }
        }
        syn::visit::visit_macro(self, node);
    }
}

fn macro_calls(tokens: TokenStream) -> Vec<Call> {
    let mut calls = Vec::new();
    let mut streams = vec![tokens];
    // Bound: each group's stream is pushed once, and a macro call holds finitely many.
    while let Some(stream) = streams.pop() {
        let tokens = stream.into_iter().collect::<Vec<_>>();
        for (index, token) in tokens.iter().enumerate() {
            let TokenTree::Group(group) = token else {
                continue;
            };
            streams.push(group.stream());
            if group.delimiter() != Delimiter::Parenthesis || index == 0 {
                continue;
            }
            if let Some(call) = tokens.get(..index).and_then(macro_call_before) {
                calls.push(call);
            }
        }
    }
    calls
}

fn macro_call_before(before: &[TokenTree]) -> Option<Call> {
    let (TokenTree::Ident(name), rest) = before.split_last()? else {
        return None;
    };
    let name = name.to_string();
    if matches!(
        name.as_str(),
        "if" | "while" | "match" | "return" | "in" | "for" | "let" | "move"
    ) {
        return None;
    }
    if let Some((TokenTree::Punct(dot), rest)) = rest.split_last()
        && dot.as_char() == '.'
    {
        return match rest.last() {
            Some(TokenTree::Ident(receiver)) if receiver == "self" => Some(Call::SelfMethod(name)),
            Some(TokenTree::Ident(receiver)) if !matches!(rest.iter().rev().nth(1), Some(TokenTree::Punct(punct)) if punct.as_char() == '.') => {
                Some(Call::LocalMethod {
                    receiver: receiver.to_string(),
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
        TokenTree::Ident(segment),
        TokenTree::Punct(first),
        TokenTree::Punct(second),
    ] = rest
        && first.as_char() == ':'
        && second.as_char() == ':'
    {
        segments.insert(0, segment.to_string());
        rest = head;
    }
    Some(Call::Path(segments))
}
