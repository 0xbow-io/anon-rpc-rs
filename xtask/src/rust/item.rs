use super::{
    Container, Cur, Delim, Error, Field, Fields, Item, ItemKind, LitKind, NodeKind, Param, Parser,
    Unit, UseEntry, ty::Style,
};

const LIST_ITEMS_MAX: usize = 1 << 16;
const USE_TREES_MAX: usize = 1 << 16;
const ITEMS_MAX: usize = 1 << 20;

#[derive(Clone, Copy)]
struct Vis {
    public: bool,
    inherited: bool,
}

impl Parser<'_> {
    pub(crate) fn item_start(&self, c: &Cur) -> bool {
        let kw2 = |word: &str| self.kw_n(c, 1, word);
        let kw3 = |word: &str| self.kw_n(c, 2, word);
        self.kw(c, "pub")
            || self.kw(c, "crate") && !self.op_n(c, 1, "::")
            || self.kw(c, "extern")
            || self.kw(c, "use")
            || self.kw(c, "static") && (kw2("mut") || self.ident_n(c, 1))
            || self.kw(c, "const")
                && !(self.group_n(c, 1, Delim::Brace)
                    || kw2("static")
                    || kw2("async") && !(kw3("unsafe") || kw3("extern") || kw3("fn"))
                    || kw2("move")
                    || self.op_n(c, 1, "|"))
            || self.kw(c, "unsafe") && !self.group_n(c, 1, Delim::Brace)
            || self.kw(c, "async") && (kw2("unsafe") || kw2("extern") || kw2("fn"))
            || [
                "fn", "mod", "type", "struct", "enum", "trait", "impl", "macro",
            ]
            .iter()
            .any(|word| self.kw(c, word))
            || self.kw(c, "union") && self.ident_n(c, 1)
            || self.kw(c, "auto") && kw2("trait")
            || self.kw(c, "default") && (kw2("unsafe") || kw2("impl"))
    }

    pub(crate) fn items_until_end(
        &mut self,
        c: &mut Cur,
        container: Container,
    ) -> Result<(), Error> {
        let mut count = 0;
        // Bound: at most ITEMS_MAX items, each consuming tokens.
        while !c.done() {
            count += 1;
            if count > ITEMS_MAX {
                return self.fail(c, "too many items");
            }
            let begin = c.pos;
            let attrs = self.outer_attrs(c)?;
            self.item_in(c, begin, attrs, container)?;
        }
        Ok(())
    }

    pub(crate) fn stmt_item(
        &mut self,
        c: &mut Cur,
        begin: usize,
        attrs: Vec<usize>,
    ) -> Result<(), Error> {
        self.item_in(c, begin, attrs, Container::Module)
    }

    fn item_in(
        &mut self,
        c: &mut Cur,
        begin: usize,
        attrs: Vec<usize>,
        container: Container,
    ) -> Result<(), Error> {
        let mut item = Item::new(ItemKind::Macro, begin, attrs);
        let vis = self.vis(c)?;
        item.public = vis.public;
        match container {
            Container::Module => self.module_item(c, &mut item, vis)?,
            Container::Impl => self.impl_item(c, &mut item, vis)?,
            Container::Trait => self.trait_item(c, &mut item, vis)?,
            Container::Foreign => self.foreign_item(c, &mut item, vis)?,
        }
        item.last = c.pos.saturating_sub(1);
        self.node(item.first, NodeKind::Item(self.items.len()));
        self.items.push(item);
        Ok(())
    }

    fn vis(&self, c: &mut Cur) -> Result<Vis, Error> {
        if !self.eat_kw(c, "pub") {
            return Ok(Vis {
                public: false,
                inherited: true,
            });
        }
        if self.group(c, Delim::Paren) {
            let mut inside = self.inside(c.pos);
            let short = ["crate", "self", "super"]
                .iter()
                .any(|word| self.kw(&inside, word))
                && inside.pos + 1 == inside.end;
            let restricted = short || self.eat_kw(&mut inside, "in");
            if restricted {
                if !short {
                    self.mod_style_path(&mut inside)?;
                    self.expect_end(&inside)?;
                }
                c.pos = self.close_of(c.pos) + 1;
                return Ok(Vis {
                    public: false,
                    inherited: false,
                });
            }
        }
        Ok(Vis {
            public: true,
            inherited: false,
        })
    }

    fn signature_next(&self, c: &Cur) -> bool {
        let mut at = c.pos;
        for word in ["const", "async", "unsafe"] {
            if self.kw_at(c, at, word) {
                at += 1;
            }
        }
        if self.kw_at(c, at, "extern") {
            at += 1;
            if self.literal_at(c, at) == Some(LitKind::Str) {
                at += 1;
            }
        }
        self.kw_at(c, at, "fn")
    }

    fn module_item(&mut self, c: &mut Cur, item: &mut Item, vis: Vis) -> Result<(), Error> {
        if self.signature_next(c) {
            item.kind = ItemKind::Fn;
            return self.function(c, item, false);
        }
        if self.kw(c, "extern") {
            return self.extern_item(c, item);
        }
        if self.kw(c, "use") {
            return self.use_item(c, item);
        }
        if self.kw(c, "static") {
            return self.static_item(c, item, false);
        }
        if self.kw(c, "const") {
            return self.const_item(c, item, ItemKind::Const, true);
        }
        if self.kw(c, "unsafe") {
            return self.unsafe_item(c, item, vis);
        }
        if self.kw(c, "mod") {
            return self.mod_item(c, item);
        }
        if self.kw(c, "type") {
            return self.type_item(c, item, ItemKind::Type);
        }
        if self.kw(c, "struct") || self.kw(c, "union") && self.ident_n(c, 1) {
            return self.struct_item(c, item);
        }
        if self.kw(c, "enum") {
            return self.enum_item(c, item);
        }
        self.module_item_rest(c, item, vis)
    }

    fn module_item_rest(&mut self, c: &mut Cur, item: &mut Item, vis: Vis) -> Result<(), Error> {
        if self.kw(c, "impl") && self.group_n(c, 1, Delim::Paren) {
            return self.fail(c, "unsupported syntax: an impl restriction");
        }
        if self.kw(c, "trait") || self.kw(c, "auto") && self.kw_n(c, 1, "trait") {
            return self.trait_def(c, item);
        }
        if vis.inherited && (self.kw(c, "impl") || self.kw(c, "default") && !self.op_n(c, 1, "!")) {
            if self.eat_kw(c, "default") || self.kw(c, "const") {
                return self.fail(c, "unsupported syntax: a `default` or `const` impl");
            }
            return self.impl_def(c, item);
        }
        if self.kw(c, "macro") {
            return self.fail(c, "unsupported syntax: a `macro` item");
        }
        if vis.inherited && self.macro_path_next(c) {
            return self.macro_item(c, item);
        }
        self.fail(c, "expected an item")
    }

    fn macro_path_next(&self, c: &Cur) -> bool {
        self.ident(c)
            || self.kw(c, "self")
            || self.kw(c, "super")
            || self.kw(c, "crate")
            || self.op(c, "::")
    }

    fn unsafe_item(&mut self, c: &mut Cur, item: &mut Item, vis: Vis) -> Result<(), Error> {
        let trait_next =
            self.kw_n(c, 1, "trait") || self.kw_n(c, 1, "auto") && self.kw_n(c, 2, "trait");
        if trait_next {
            return self.trait_def(c, item);
        }
        if vis.inherited && self.kw_n(c, 1, "impl") {
            return self.impl_def(c, item);
        }
        if self.kw_n(c, 1, "extern") {
            c.pos += 1;
            return self.extern_item(c, item);
        }
        if self.kw_n(c, 1, "mod") {
            return self.mod_item(c, item);
        }
        self.fail(c, "expected an item after `unsafe`")
    }

    fn function(&mut self, c: &mut Cur, item: &mut Item, allow_omitted: bool) -> Result<(), Error> {
        self.signature(c, item)?;
        if self.eat_op(c, ";") {
            if allow_omitted {
                return Ok(());
            }
            return self.fail(c, "unsupported syntax: a function without a body");
        }
        let open = self.expect_group(c, Delim::Brace)?;
        item.body = Some(open);
        self.queue(Unit::Block, open, Some(self.items.len()));
        Ok(())
    }

    fn signature(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        self.eat_kw(c, "const");
        self.eat_kw(c, "async");
        self.eat_kw(c, "unsafe");
        if self.eat_kw(c, "extern") && self.literal_at(c, c.pos) == Some(LitKind::Str) {
            item.abi = Some(c.pos);
            c.pos += 1;
        }
        item.keyword = c.pos;
        self.expect_kw(c, "fn")?;
        item.ident = Some(self.expect_ident(c)?);
        self.generics(c, item)?;
        let open = self.expect_group(c, Delim::Paren)?;
        let mut inside = self.inside(open);
        self.fn_params(&mut inside, item)?;
        if self.eat_op(c, "->") {
            let start = c.pos;
            self.ty(c, true)?;
            item.output = Some(start..c.pos);
        }
        self.where_clause(c)
    }

    fn fn_params(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        let mut receiver = false;
        // Bound: each pass consumes a parameter from a finite group.
        while !c.done() {
            self.outer_attrs(c)?;
            if self.eat_op(c, "...") {
                item.variadic = true;
                self.eat_op(c, ",");
                return self.expect_end(c);
            }
            if let Some(param) = self.receiver(c)? {
                if receiver || !item.params.is_empty() {
                    return self.fail(c, "unexpected method receiver");
                }
                receiver = true;
                item.params.push(param);
            } else if self.typed_param(c, item)? {
                self.eat_op(c, ",");
                return self.expect_end(c);
            }
            if c.done() {
                break;
            }
            self.expect_op(c, ",")?;
        }
        Ok(())
    }

    fn receiver(&mut self, c: &mut Cur) -> Result<Option<Param>, Error> {
        let mut ahead = *c;
        let reference = self.eat_op(&mut ahead, "&");
        if reference && self.lifetime_at(&ahead, ahead.pos) {
            ahead.pos += 1;
        }
        self.eat_kw(&mut ahead, "mut");
        if !self.kw(&ahead, "self") {
            return Ok(None);
        }
        ahead.pos += 1;
        if self.op(&ahead, "::") {
            return self.fail(&ahead, "expected `:`");
        }
        *c = ahead;
        let start = c.pos;
        if !reference && self.eat_op(c, ":") {
            let start = c.pos;
            self.ty(c, true)?;
            return Ok(Some(Param {
                receiver: true,
                binding: None,
                ty: start..c.pos,
            }));
        }
        Ok(Some(Param {
            receiver: true,
            binding: None,
            ty: start..start,
        }))
    }

    fn typed_param(&mut self, c: &mut Cur, item: &mut Item) -> Result<bool, Error> {
        let start = c.pos;
        let mut binding = None;
        if !(self.ident(c) && self.op_n(c, 1, "<")) {
            self.pat_single(c)?;
            binding = self.binding_of(start, c.pos);
            self.expect_op(c, ":")?;
            if self.eat_op(c, "...") {
                item.variadic = true;
                return Ok(true);
            }
        }
        let ty_start = c.pos;
        self.ty(c, true)?;
        self.node(
            start,
            NodeKind::PatType {
                binding,
                ty: ty_start..c.pos,
            },
        );
        item.params.push(Param {
            receiver: false,
            binding,
            ty: ty_start..c.pos,
        });
        Ok(false)
    }

    fn generics(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        if !self.eat_op(c, "<") {
            return Ok(());
        }
        let mut count = 0;
        // Bound: at most LIST_ITEMS_MAX parameters, each consuming tokens.
        while !self.op(c, ">") {
            count += 1;
            if count > LIST_ITEMS_MAX {
                return self.fail(c, "too many generic parameters");
            }
            self.generic_param(c, item)?;
            if self.op(c, ">") {
                break;
            }
            self.expect_op(c, ",")?;
        }
        item.generic_params = count;
        self.expect_op(c, ">")
    }

    fn generic_param(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        let mut ahead = *c;
        self.outer_attrs(&mut ahead)?;
        if self.lifetime_at(&ahead, ahead.pos) {
            return self.lifetime_param(c);
        }
        self.outer_attrs(c)?;
        if self.eat_kw(c, "const") {
            self.expect_ident(c)?;
            self.expect_op(c, ":")?;
            self.ty(c, true)?;
            if self.eat_op(c, "=") {
                self.const_argument(c)?;
            }
            return Ok(());
        }
        if self.eat_kw(c, "_") {
            return Ok(());
        }
        let ident = self.expect_ident(c)?;
        item.type_params.push(ident);
        if self.eat_op(c, ":") {
            self.bounds_until(c, &[",", ">", "="], false)?;
        }
        if self.eat_op(c, "=") {
            self.ty(c, true)?;
        }
        Ok(())
    }

    fn bounds_until(
        &mut self,
        c: &mut Cur,
        stops: &[&str],
        brace_stops: bool,
    ) -> Result<(), Error> {
        let mut count = 0;
        // Bound: at most LIST_ITEMS_MAX bounds, each consuming tokens.
        loop {
            count += 1;
            if count > LIST_ITEMS_MAX {
                return self.fail(c, "too many bounds");
            }
            let stop = c.done()
                || stops.iter().any(|op| self.op(c, op)) && !self.op(c, "::")
                || brace_stops && self.group(c, Delim::Brace);
            if stop {
                return Ok(());
            }
            self.one_bound(c, true)?;
            if !self.eat_op(c, "+") {
                return Ok(());
            }
        }
    }

    pub(crate) fn where_clause(&mut self, c: &mut Cur) -> Result<(), Error> {
        if !self.eat_kw(c, "where") {
            return Ok(());
        }
        if self.generics_not_qpath(c, c.pos) {
            return self.fail(
                c,
                "generic parameters on `where` clauses are reserved for future use",
            );
        }
        let mut count = 0;
        // Bound: at most LIST_ITEMS_MAX predicates, each consuming tokens.
        loop {
            count += 1;
            if count > LIST_ITEMS_MAX {
                return self.fail(c, "too many predicates");
            }
            let stop = c.done()
                || self.group(c, Delim::Brace)
                || self.op(c, ",")
                || self.op(c, ";")
                || self.op(c, ":") && !self.op(c, "::")
                || self.op(c, "=");
            if stop {
                return Ok(());
            }
            self.predicate(c)?;
            if !self.eat_op(c, ",") {
                return Ok(());
            }
        }
    }

    fn predicate(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.outer_attrs(c)?;
        if self.lifetime_at(c, c.pos) && self.op_n(c, 1, ":") {
            c.pos += 2;
            let mut count = 0;
            // Bound: at most LIST_ITEMS_MAX lifetimes, each consuming tokens.
            while !(c.done()
                || self.group(c, Delim::Brace)
                || [",", ";", ":", "="].iter().any(|op| self.op(c, op)))
            {
                count += 1;
                if count > LIST_ITEMS_MAX || !self.lifetime_at(c, c.pos) {
                    return self.fail(c, "expected a lifetime");
                }
                c.pos += 1;
                if !self.eat_op(c, "+") {
                    break;
                }
            }
            return Ok(());
        }
        if self.kw(c, "for") {
            self.bound_lifetimes(c)?;
        }
        self.ty(c, true)?;
        self.expect_op(c, ":")?;
        self.bounds_until(c, &[",", ";", ":", "="], true)
    }
}

impl Parser<'_> {
    fn extern_item(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        self.expect_kw(c, "extern")?;
        if self.eat_kw(c, "crate") {
            item.kind = ItemKind::ExternCrate;
            item.ident = Some(self.expect_any_ident(c)?);
            if self.eat_kw(c, "as") {
                self.expect_any_ident(c)?;
            }
            return self.expect_op(c, ";");
        }
        if self.literal_at(c, c.pos) == Some(LitKind::Str) {
            item.abi = Some(c.pos);
            c.pos += 1;
        }
        item.kind = ItemKind::ForeignMod;
        let open = self.expect_group(c, Delim::Brace)?;
        item.body = Some(open);
        self.queue(
            Unit::Items(Container::Foreign),
            open,
            Some(self.items.len()),
        );
        Ok(())
    }

    fn mod_item(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        item.kind = ItemKind::Mod;
        self.eat_kw(c, "unsafe");
        self.expect_kw(c, "mod")?;
        item.ident = Some(self.expect_ident(c)?);
        if self.eat_op(c, ";") {
            return Ok(());
        }
        let open = self.expect_group(c, Delim::Brace)?;
        item.body = Some(open);
        self.queue(Unit::Items(Container::Module), open, Some(self.items.len()));
        Ok(())
    }

    fn static_item(&mut self, c: &mut Cur, item: &mut Item, foreign: bool) -> Result<(), Error> {
        item.kind = if foreign {
            ItemKind::ForeignStatic
        } else {
            ItemKind::Static
        };
        self.expect_kw(c, "static")?;
        self.eat_kw(c, "mut");
        item.ident = Some(self.expect_ident(c)?);
        if self.op(c, "=") {
            return self.fail(c, "unsupported syntax: a `static` without a type");
        }
        self.expect_op(c, ":")?;
        let start = c.pos;
        self.ty(c, true)?;
        item.ty = Some(start..c.pos);
        if foreign {
            return self.expect_op(c, ";");
        }
        if self.op(c, ";") {
            return self.fail(c, "unsupported syntax: a `static` without a value");
        }
        self.expect_op(c, "=")?;
        let start = c.pos;
        self.expr(c)?;
        item.value = Some(start..c.pos);
        self.expect_op(c, ";")
    }

    fn const_item(
        &mut self,
        c: &mut Cur,
        item: &mut Item,
        kind: ItemKind,
        require_value: bool,
    ) -> Result<(), Error> {
        item.kind = kind;
        self.expect_kw(c, "const")?;
        let named =
            self.ident(c) && !(self.kw(c, "auto") && self.kw_n(c, 1, "trait")) || self.kw(c, "_");
        if !named {
            return self.fail(c, "unsupported syntax: a `const` trait or impl");
        }
        item.ident = Some(c.pos);
        c.pos += 1;
        if self.op(c, "<") {
            return self.fail(c, "unsupported syntax: a generic `const`");
        }
        self.expect_op(c, ":")?;
        let start = c.pos;
        self.ty(c, true)?;
        item.ty = Some(start..c.pos);
        if self.eat_op(c, "=") {
            let start = c.pos;
            self.expr(c)?;
            item.value = Some(start..c.pos);
        } else if require_value {
            return self.fail(c, "unsupported syntax: a `const` without a value");
        }
        if self.kw(c, "where") {
            return self.fail(c, "unsupported syntax: a `const` with a where clause");
        }
        self.expect_op(c, ";")
    }

    fn type_item(&mut self, c: &mut Cur, item: &mut Item, kind: ItemKind) -> Result<(), Error> {
        item.kind = kind;
        self.expect_kw(c, "type")?;
        item.ident = Some(self.expect_ident(c)?);
        self.generics(c, item)?;
        let bounds = self.eat_op(c, ":");
        if bounds {
            if !matches!(kind, ItemKind::TraitType) {
                return self.fail(c, "unsupported syntax: a type alias with bounds");
            }
            self.bounds_until(c, &[";", "="], false)?;
            if self.kw(c, "where") {
                self.where_clause(c)?;
            }
        }
        self.where_clause(c)?;
        if self.eat_op(c, "=") {
            let start = c.pos;
            self.ty(c, true)?;
            item.ty = Some(start..c.pos);
            self.where_clause(c)?;
        } else if !matches!(kind, ItemKind::TraitType | ItemKind::ForeignType) {
            return self.fail(c, "unsupported syntax: a type alias without a type");
        }
        self.expect_op(c, ";")
    }

    fn struct_item(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        let union = self.eat_kw(c, "union");
        if !union {
            self.expect_kw(c, "struct")?;
        }
        item.kind = if union {
            ItemKind::Union
        } else {
            ItemKind::Struct
        };
        item.ident = Some(self.expect_ident(c)?);
        self.generics(c, item)?;
        let where_first = self.kw(c, "where");
        self.where_clause(c)?;
        if union || self.group(c, Delim::Brace) {
            let open = self.expect_group(c, Delim::Brace)?;
            item.shape = Fields::Named;
            item.fields = self.named_fields(open)?;
            return Ok(());
        }
        if !where_first && self.group(c, Delim::Paren) {
            let open = self.expect_group(c, Delim::Paren)?;
            item.shape = Fields::Tuple;
            item.fields = self.tuple_fields(open)?;
            self.where_clause(c)?;
        }
        self.expect_op(c, ";")
    }

    fn named_fields(&mut self, open: usize) -> Result<Vec<Field>, Error> {
        let mut c = self.inside(open);
        let mut fields = Vec::new();
        // Bound: each pass consumes a field from a finite group.
        while !c.done() {
            self.outer_attrs(&mut c)?;
            self.vis(&mut c)?;
            if self.kw(&c, "_") {
                return self.fail(&c, "unsupported syntax: an unnamed field");
            }
            let ident = self.expect_ident(&mut c)?;
            self.expect_op(&mut c, ":")?;
            let start = c.pos;
            self.ty(&mut c, true)?;
            fields.push(Field {
                ident: Some(ident),
                ty: start..c.pos,
            });
            if self.eat_op(&mut c, "=") {
                self.expr(&mut c)?;
            }
            if c.done() {
                break;
            }
            self.expect_op(&mut c, ",")?;
        }
        Ok(fields)
    }

    fn tuple_fields(&mut self, open: usize) -> Result<Vec<Field>, Error> {
        let mut c = self.inside(open);
        let mut fields = Vec::new();
        // Bound: each pass consumes a field from a finite group.
        while !c.done() {
            self.outer_attrs(&mut c)?;
            self.vis(&mut c)?;
            let start = c.pos;
            self.ty(&mut c, true)?;
            fields.push(Field {
                ident: None,
                ty: start..c.pos,
            });
            if self.op(&c, "=") {
                return self.fail(
                    &c,
                    "field default value is only supported in structs with named fields",
                );
            }
            if c.done() {
                break;
            }
            self.expect_op(&mut c, ",")?;
        }
        Ok(fields)
    }

    fn enum_item(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        item.kind = ItemKind::Enum;
        self.expect_kw(c, "enum")?;
        item.ident = Some(self.expect_ident(c)?);
        self.generics(c, item)?;
        self.where_clause(c)?;
        let open = self.expect_group(c, Delim::Brace)?;
        let mut inside = self.inside(open);
        // Bound: each pass consumes a variant from a finite group.
        while !inside.done() {
            self.outer_attrs(&mut inside)?;
            self.vis(&mut inside)?;
            self.expect_ident(&mut inside)?;
            if self.group(&inside, Delim::Brace) {
                let open = self.expect_group(&mut inside, Delim::Brace)?;
                self.named_fields(open)?;
            } else if self.group(&inside, Delim::Paren) {
                let open = self.expect_group(&mut inside, Delim::Paren)?;
                self.tuple_fields(open)?;
            }
            if self.eat_op(&mut inside, "=") {
                self.expr(&mut inside)?;
            }
            if inside.done() {
                break;
            }
            self.expect_op(&mut inside, ",")?;
        }
        Ok(())
    }

    fn trait_def(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        item.kind = ItemKind::Trait;
        self.eat_kw(c, "unsafe");
        self.eat_kw(c, "auto");
        self.expect_kw(c, "trait")?;
        item.ident = Some(self.expect_ident(c)?);
        self.generics(c, item)?;
        if self.op(c, "=") {
            return self.fail(c, "unsupported syntax: a trait alias");
        }
        if self.eat_op(c, ":") {
            let mut count = 0;
            // Bound: at most LIST_ITEMS_MAX bounds, each consuming tokens.
            while !(self.kw(c, "where") || self.group(c, Delim::Brace)) {
                count += 1;
                if count > LIST_ITEMS_MAX {
                    return self.fail(c, "too many bounds");
                }
                self.one_bound(c, true)?;
                if self.kw(c, "where") || self.group(c, Delim::Brace) {
                    break;
                }
                self.expect_op(c, "+")?;
            }
        }
        self.where_clause(c)?;
        let open = self.expect_group(c, Delim::Brace)?;
        item.body = Some(open);
        self.queue(Unit::Items(Container::Trait), open, Some(self.items.len()));
        Ok(())
    }

    fn impl_def(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        item.kind = ItemKind::Impl;
        self.eat_kw(c, "unsafe");
        self.expect_kw(c, "impl")?;
        if self.generics_not_qpath(c, c.pos) {
            self.generics(c, item)?;
        }
        let negative = self.op(c, "!") && !self.group_n(c, 1, Delim::Brace);
        if negative {
            c.pos += 1;
        }
        let first = c.pos;
        if self.path_start(c) && !self.op(c, "<") {
            let mut ahead = *c;
            let path = self.path(&mut ahead, Style::Type)?;
            if self.kw(&ahead, "for") {
                *c = ahead;
                c.pos += 1;
                item.trait_last = path.segments.last().copied();
                item.trait_args = path.last_args;
            }
        }
        if item.trait_last.is_none() {
            self.ty(c, true)?;
            if self.kw(c, "for") {
                return self.fail(c, "unsupported syntax: an impl of a non-path trait");
            }
            if negative {
                return self.fail(c, "inherent impls cannot be negative");
            }
            item.ty = Some(first..c.pos);
        } else {
            let start = c.pos;
            self.ty(c, true)?;
            item.ty = Some(start..c.pos);
        }
        self.where_clause(c)?;
        let open = self.expect_group(c, Delim::Brace)?;
        item.body = Some(open);
        self.queue(Unit::Items(Container::Impl), open, Some(self.items.len()));
        Ok(())
    }

    fn macro_item(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        item.kind = ItemKind::Macro;
        let leading = self.op(c, "::");
        let path = self.mod_style_path(c)?;
        self.expect_op(c, "!")?;
        if self.ident(c) || self.kw(c, "try") {
            item.ident = Some(c.pos);
            c.pos += 1;
        }
        if !self.any_group(c) {
            return self.fail(c, "expected a macro body");
        }
        let open = c.pos;
        let brace = self.group(c, Delim::Brace);
        self.macro_node(&path, open);
        item.body = Some(open);
        if !leading {
            item.path = path;
        }
        c.pos = self.close_of(open) + 1;
        if !brace {
            self.expect_op(c, ";")?;
        }
        Ok(())
    }

    fn impl_item(&mut self, c: &mut Cur, item: &mut Item, vis: Vis) -> Result<(), Error> {
        let default = self.kw(c, "default") && !self.op_n(c, 1, "!");
        if default {
            c.pos += 1;
        }
        if self.signature_next(c) {
            item.kind = ItemKind::ImplFn;
            return self.function(c, item, false);
        }
        if self.kw(c, "const") {
            return self.const_item(c, item, ItemKind::ImplConst, true);
        }
        if self.kw(c, "type") {
            return self.type_item(c, item, ItemKind::ImplType);
        }
        if vis.inherited && !default && self.macro_path_next(c) {
            return self.macro_item(c, item);
        }
        self.fail(c, "expected an impl item")
    }

    fn trait_item(&mut self, c: &mut Cur, item: &mut Item, vis: Vis) -> Result<(), Error> {
        if !vis.inherited {
            return self.fail(c, "unsupported syntax: visibility on a trait item");
        }
        if self.signature_next(c) {
            item.kind = ItemKind::TraitFn;
            return self.function(c, item, true);
        }
        if self.kw(c, "const") {
            return self.const_item(c, item, ItemKind::TraitConst, false);
        }
        if self.kw(c, "type") {
            return self.type_item(c, item, ItemKind::TraitType);
        }
        if self.macro_path_next(c) {
            return self.macro_item(c, item);
        }
        self.fail(c, "expected a trait item")
    }

    fn foreign_item(&mut self, c: &mut Cur, item: &mut Item, vis: Vis) -> Result<(), Error> {
        self.eat_kw(c, "safe");
        if self.signature_next(c) {
            item.kind = ItemKind::ForeignFn;
            self.signature(c, item)?;
            return self.expect_op(c, ";");
        }
        if self.kw(c, "static") {
            return self.static_item(c, item, true);
        }
        if self.kw(c, "type") {
            item.kind = ItemKind::ForeignType;
            c.pos += 1;
            item.ident = Some(self.expect_ident(c)?);
            return self.expect_op(c, ";");
        }
        if vis.inherited && self.macro_path_next(c) {
            return self.macro_item(c, item);
        }
        self.fail(c, "expected a foreign item")
    }

    fn use_item(&mut self, c: &mut Cur, item: &mut Item) -> Result<(), Error> {
        item.kind = ItemKind::Use;
        self.expect_kw(c, "use")?;
        let leading = self.eat_op(c, "::");
        if leading && self.group(c, Delim::Brace) {
            return self.fail(c, "unsupported syntax: `use ::{...}`");
        }
        let mut pending = Vec::new();
        self.use_tree(c, Vec::new(), &mut pending, &mut item.uses)?;
        let mut count = 0;
        // Bound: at most USE_TREES_MAX trees, each popped once.
        while let Some((prefix, mut tree, list)) = pending.pop() {
            count += 1;
            if count > USE_TREES_MAX {
                return self.fail(c, "too many use trees");
            }
            if list {
                self.use_list(&mut tree, &prefix, &mut pending)?;
            } else {
                self.use_tree(&mut tree, prefix, &mut pending, &mut item.uses)?;
                self.expect_end(&tree)?;
            }
        }
        self.expect_op(c, ";")
    }

    fn use_list(
        &mut self,
        c: &mut Cur,
        prefix: &[usize],
        pending: &mut Vec<(Vec<usize>, Cur, bool)>,
    ) -> Result<(), Error> {
        let mut trees = Vec::new();
        // Bound: each pass consumes a tree from a finite group.
        while !c.done() {
            let start = c.pos;
            self.skip_use_tree(c)?;
            trees.push(Cur {
                pos: start,
                end: c.pos,
            });
            if c.done() {
                break;
            }
            self.expect_op(c, ",")?;
        }
        for tree in trees.into_iter().rev() {
            pending.push((prefix.to_vec(), tree, false));
        }
        Ok(())
    }

    fn skip_use_tree(&self, c: &mut Cur) -> Result<(), Error> {
        let start = c.pos;
        // Bound: each pass consumes a token tree from a finite group.
        while !c.done() && !self.op(c, ",") {
            c.pos = self.tree_after(c.pos);
        }
        if c.pos == start {
            return self.fail(c, "expected a use tree");
        }
        Ok(())
    }

    fn use_tree(
        &mut self,
        c: &mut Cur,
        mut prefix: Vec<usize>,
        pending: &mut Vec<(Vec<usize>, Cur, bool)>,
        uses: &mut Vec<UseEntry>,
    ) -> Result<(), Error> {
        let mut count = 0;
        // Bound: at most LIST_ITEMS_MAX segments, each consuming tokens.
        loop {
            count += 1;
            if count > LIST_ITEMS_MAX {
                return self.fail(c, "a use path too long");
            }
            if self.eat_op(c, "*") {
                uses.push(UseEntry::Glob { path: prefix });
                return Ok(());
            }
            if self.group(c, Delim::Brace) {
                let open = self.expect_group(c, Delim::Brace)?;
                pending.push((prefix, self.inside(open), true));
                return Ok(());
            }
            let named = self.ident(c)
                || ["self", "super", "crate", "try", "Self"]
                    .iter()
                    .any(|word| self.kw(c, word));
            if !named || self.kw(c, "Self") {
                return self.fail(c, "expected a use tree");
            }
            let ident = c.pos;
            c.pos += 1;
            if self.eat_op(c, "::") {
                prefix.push(ident);
                continue;
            }
            prefix.push(ident);
            let alias = if self.eat_kw(c, "as") {
                if !(self.ident(c) || self.kw(c, "_")) {
                    return self.fail(c, "expected an identifier or `_`");
                }
                c.pos += 1;
                c.pos - 1
            } else {
                ident
            };
            uses.push(UseEntry::Name {
                alias,
                path: prefix,
            });
            return Ok(());
        }
    }
}
