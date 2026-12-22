use super::{Cur, Delim, Error, LitKind, NodeKind, Parser, Unit};

const TYPE_TASKS_MAX: usize = 4096;
const TYPE_STEPS_MAX: usize = 1 << 22;
const LIST_ITEMS_MAX: usize = 4096;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Style {
    Expr,
    Type,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct PathInfo {
    pub(crate) qself: Option<std::ops::Range<usize>>,
    pub(crate) segments: Vec<usize>,
    pub(crate) leading_colon: bool,
    pub(crate) args: bool,
    pub(crate) last_args: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    SinglePath,
    PlainPath,
    Other,
}

#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "four independent switches of the bound grammar, as syn has them"
)]
struct BoundsTask {
    allow_plus: bool,
    precise: bool,
    allow_const: bool,
    trait_seen: bool,
}

#[derive(Clone, Copy)]
enum Task {
    Type {
        allow_plus: bool,
    },
    Shape(Shape),
    Exit {
        close: usize,
        end: usize,
    },
    ParenFirst {
        close: usize,
        end: usize,
        allow_plus: bool,
    },
    TupleMore,
    SliceRest,
    PlusBounds,
    FnArgs {
        first: bool,
    },
    ReturnType,
    Path {
        style: Style,
    },
    QselfType {
        style: Style,
    },
    QselfTrait {
        style: Style,
    },
    Segments {
        style: Style,
        qpath: bool,
    },
    PathDone,
    PathMacro {
        allow_plus: bool,
        lifetimes: bool,
    },
    Args,
    AfterArg,
    ArgAfterType,
    Bounds(BoundsTask),
    Bound {
        precise: bool,
        allow_const: bool,
    },
    TraitBoundAfterPath,
    ParenArgs {
        first: bool,
    },
    ConstraintBounds,
    ConstraintMore,
}

struct Types<'p, 's> {
    p: &'p mut Parser<'s>,
    tasks: Vec<Task>,
    paths: Vec<PathInfo>,
    finished: Option<PathInfo>,
    shape: Shape,
    traits: Vec<bool>,
}

impl Parser<'_> {
    pub(crate) fn ty(&mut self, c: &mut Cur, allow_plus: bool) -> Result<(), Error> {
        Types::run(self, c, Task::Type { allow_plus }).map(|_| ())
    }

    pub(crate) fn path(&mut self, c: &mut Cur, style: Style) -> Result<PathInfo, Error> {
        Types::run(self, c, Task::Path { style }).map(Option::unwrap_or_default)
    }

    pub(crate) fn one_bound(&mut self, c: &mut Cur, allow_const: bool) -> Result<(), Error> {
        let task = Task::Bound {
            precise: false,
            allow_const,
        };
        Types::run(self, c, task).map(|_| ())
    }

    pub(crate) fn bound_lifetimes(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.expect_kw(c, "for")?;
        self.expect_op(c, "<")?;
        let mut count = 0;
        // Bound: at most LIST_ITEMS_MAX parameters, each consuming tokens.
        while !self.op(c, ">") {
            count += 1;
            if count > LIST_ITEMS_MAX {
                return self.fail(c, "too many lifetimes");
            }
            self.lifetime_param(c)?;
            if self.op(c, ">") {
                break;
            }
            self.expect_op(c, ",")?;
        }
        self.expect_op(c, ">")
    }

    pub(crate) fn lifetime_param(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.outer_attrs(c)?;
        if !self.lifetime_at(c, c.pos) {
            return self.fail(c, "expected a lifetime");
        }
        c.pos += 1;
        if self.eat_op(c, ":") {
            let mut count = 0;
            // Bound: at most LIST_ITEMS_MAX bounds, each consuming tokens.
            while !(c.done() || self.op(c, ",") || self.op(c, ">")) {
                count += 1;
                if count > LIST_ITEMS_MAX || !self.lifetime_at(c, c.pos) {
                    return self.fail(c, "expected a lifetime");
                }
                c.pos += 1;
                if !self.eat_op(c, "+") {
                    break;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn const_argument(&mut self, c: &mut Cur) -> Result<(), Error> {
        if let Some(length) = self.lit_len_at(c, c.pos) {
            c.pos += length;
            return Ok(());
        }
        if self.ident(c) {
            let start = self.segments.len();
            self.segments.push(c.pos);
            self.node(
                c.pos,
                NodeKind::Path {
                    qself: None,
                    segments: start..start + 1,
                },
            );
            c.pos += 1;
            return Ok(());
        }
        let open = self.expect_group(c, Delim::Brace)?;
        self.queue(Unit::Block, open, None);
        Ok(())
    }

    pub(crate) fn can_start_bound(&self, c: &Cur, allow_const: bool) -> bool {
        self.any_ident_at(c, c.pos)
            || self.op(c, "::")
            || self.op(c, "?")
            || self.lifetime_at(c, c.pos)
            || self.group(c, Delim::Paren)
            || allow_const && (self.group(c, Delim::Bracket) || self.kw(c, "const"))
    }

    pub(crate) fn path_start(&self, c: &Cur) -> bool {
        self.ident(c)
            || ["super", "self", "Self", "crate"]
                .iter()
                .any(|keyword| self.kw(c, keyword))
            || self.op(c, "::")
            || self.op(c, "<")
    }

    pub(crate) fn generics_not_qpath(&self, c: &Cur, at: usize) -> bool {
        self.op_at(c, at, "<")
            && (self.op_at(c, at + 1, ">")
                || self.pound_at(c, at + 1)
                || (self.lifetime_at(c, at + 1) || self.ident_at(c, at + 1))
                    && (self.op_at(c, at + 2, ">")
                        || self.op_at(c, at + 2, ",")
                        || self.op_at(c, at + 2, ":") && !self.op_at(c, at + 2, "::")
                        || self.op_at(c, at + 2, "="))
                || self.kw_at(c, at + 1, "const"))
    }

    pub(crate) fn generic_args(&mut self, c: &mut Cur) -> Result<(), Error> {
        Types::run(self, c, Task::Args).map(|_| ())
    }
}

impl<'p, 's> Types<'p, 's> {
    fn run(p: &'p mut Parser<'s>, c: &mut Cur, task: Task) -> Result<Option<PathInfo>, Error> {
        let mut machine = Types {
            p,
            tasks: vec![task],
            paths: Vec::new(),
            finished: None,
            shape: Shape::Other,
            traits: Vec::new(),
        };
        let mut steps = 0;
        // Bound: each step consumes tokens or pops a task, at most TYPE_STEPS_MAX.
        while let Some(task) = machine.tasks.pop() {
            steps += 1;
            if steps > TYPE_STEPS_MAX {
                return machine.p.fail(c, "a type too large to read");
            }
            machine.step(c, task)?;
        }
        Ok(machine.finished)
    }

    fn push(&mut self, c: &Cur, task: Task) -> Result<(), Error> {
        if self.tasks.len() == TYPE_TASKS_MAX {
            return self.p.fail(c, "a type nested too deeply");
        }
        self.tasks.push(task);
        Ok(())
    }

    fn enter(&mut self, c: &mut Cur, open: usize) -> Result<(), Error> {
        let close = self.p.close_of(open);
        self.push(c, Task::Exit { close, end: c.end })?;
        c.pos = open + 1;
        c.end = close;
        Ok(())
    }

    fn step(&mut self, c: &mut Cur, task: Task) -> Result<(), Error> {
        match task {
            Task::Type { allow_plus } => self.ty(c, allow_plus),
            Task::Shape(shape) => {
                self.shape = shape;
                Ok(())
            }
            Task::Exit { close, end } => {
                if c.pos != close {
                    return self.p.fail(c, "unexpected token");
                }
                c.pos = close + 1;
                c.end = end;
                Ok(())
            }
            Task::ParenFirst {
                close,
                end,
                allow_plus,
            } => self.paren_first(c, close, end, allow_plus),
            Task::TupleMore => self.tuple_more(c),
            Task::SliceRest => {
                self.slice_rest(c);
                Ok(())
            }
            Task::PlusBounds => self.plus_bounds(c),
            Task::FnArgs { first } => self.fn_args(c, first),
            Task::ReturnType => self.return_type(c),
            Task::Path { style } => self.path_begin(c, style),
            Task::QselfType { style } => self.qself_type(c, style),
            Task::QselfTrait { style } => self.qself_trait(c, style),
            Task::Segments { style, qpath } => self.segments(c, style, qpath),
            Task::PathDone => {
                self.finished = self.paths.pop();
                Ok(())
            }
            Task::PathMacro {
                allow_plus,
                lifetimes,
            } => self.path_macro(c, allow_plus, lifetimes),
            other => self.step_bounds(c, other),
        }
    }

    fn step_bounds(&mut self, c: &mut Cur, task: Task) -> Result<(), Error> {
        match task {
            Task::Args => self.args(c),
            Task::AfterArg => self.after_arg(c),
            Task::ArgAfterType => self.arg_after_type(c),
            Task::Bounds(task) => self.bounds(c, task),
            Task::Bound {
                precise,
                allow_const,
            } => self.bound(c, precise, allow_const),
            Task::TraitBoundAfterPath => self.trait_bound_after_path(c),
            Task::ParenArgs { first } => self.paren_args(c, first),
            Task::ConstraintBounds => self.constraint_bounds(c),
            Task::ConstraintMore => {
                if self.p.eat_op(c, "+") {
                    return self.push(c, Task::ConstraintBounds);
                }
                self.after_arg(c)
            }
            _ => self.p.fail(c, "a type reader state out of place"),
        }
    }

    fn ty(&mut self, c: &mut Cur, allow_plus: bool) -> Result<(), Error> {
        self.shape = Shape::Other;
        let mut lifetimes = false;
        if self.p.kw(c, "for") {
            self.p.bound_lifetimes(c)?;
            lifetimes = true;
            let next_ok = self.p.ident(c)
                || ["fn", "unsafe", "extern", "super", "self", "Self", "crate"]
                    .iter()
                    .any(|keyword| self.p.kw(c, keyword));
            if !next_ok {
                return self.p.fail(c, "expected a type after `for<...>`");
            }
        }
        if self.p.path_start(c) && !self.p.kw(c, "unsafe") {
            self.push(
                c,
                Task::PathMacro {
                    allow_plus,
                    lifetimes,
                },
            )?;
            return self.path_begin(c, Style::Type);
        }
        self.push(c, Task::Shape(Shape::Other))?;
        if self.p.group(c, Delim::Paren) {
            return self.paren(c, allow_plus);
        }
        if self.p.kw(c, "unsafe") && self.p.op_n(c, 1, "<") {
            return self
                .p
                .fail(c, "unsupported syntax: `unsafe<...>` binder type");
        }
        if self.p.kw(c, "fn") || self.p.kw(c, "unsafe") || self.p.kw(c, "extern") {
            return self.fn_pointer(c);
        }
        if lifetimes {
            return self.p.fail(c, "expected a type after `for<...>`");
        }
        self.ty_rest(c, allow_plus)
    }

    fn ty_rest(&mut self, c: &mut Cur, allow_plus: bool) -> Result<(), Error> {
        if self.p.eat_kw(c, "dyn") {
            if self.p.op(c, "*") {
                return self.p.fail(c, "unsupported syntax: `dyn*`");
            }
            return self.trait_bounds(c, allow_plus, false, false);
        }
        if self.p.group(c, Delim::Bracket) {
            let open = c.pos;
            self.enter(c, open)?;
            self.push(c, Task::SliceRest)?;
            return self.push(c, Task::Type { allow_plus: true });
        }
        if self.p.eat_op(c, "*") {
            if !(self.p.eat_kw(c, "const") || self.p.eat_kw(c, "mut")) {
                return self.p.fail(c, "expected `const` or `mut`");
            }
            return self.push(c, Task::Type { allow_plus: false });
        }
        if self.p.eat_op(c, "&") {
            if self.p.lifetime_at(c, c.pos) {
                c.pos += 1;
            }
            self.p.eat_kw(c, "mut");
            return self.push(c, Task::Type { allow_plus: false });
        }
        if self.p.eat_op(c, "!") || self.p.eat_kw(c, "_") {
            return Ok(());
        }
        if self.p.eat_kw(c, "impl") {
            return self.trait_bounds(c, allow_plus, true, true);
        }
        if self.p.lifetime_at(c, c.pos) {
            return self.trait_bounds(c, true, false, false);
        }
        self.p.fail(c, "expected a type")
    }

    fn trait_bounds(
        &mut self,
        c: &mut Cur,
        allow_plus: bool,
        precise: bool,
        allow_const: bool,
    ) -> Result<(), Error> {
        self.traits.push(false);
        self.push(
            c,
            Task::Bounds(BoundsTask {
                allow_plus,
                precise,
                allow_const,
                trait_seen: false,
            }),
        )?;
        self.push(
            c,
            Task::Bound {
                precise,
                allow_const,
            },
        )
    }

    fn paren(&mut self, c: &mut Cur, allow_plus: bool) -> Result<(), Error> {
        let outer_end = c.end;
        let open = c.pos;
        let close = self.p.close_of(open);
        if close == open + 1 {
            c.pos = close + 1;
            return Ok(());
        }
        c.pos = open + 1;
        c.end = close;
        if self.p.lifetime_at(c, c.pos) {
            self.push(
                c,
                Task::Exit {
                    close,
                    end: outer_end,
                },
            )?;
            return self.trait_bounds(c, true, false, false);
        }
        if self.p.op(c, "?") {
            self.push(c, Task::PlusBounds)?;
            self.push(
                c,
                Task::Exit {
                    close,
                    end: outer_end,
                },
            )?;
            return self.push(
                c,
                Task::Bound {
                    precise: false,
                    allow_const: false,
                },
            );
        }
        self.push(
            c,
            Task::ParenFirst {
                close,
                end: outer_end,
                allow_plus,
            },
        )?;
        self.push(c, Task::Type { allow_plus: true })
    }

    fn paren_first(
        &mut self,
        c: &mut Cur,
        close: usize,
        end: usize,
        allow_plus: bool,
    ) -> Result<(), Error> {
        if self.p.eat_op(c, ",") {
            self.push(c, Task::Exit { close, end })?;
            return self.push(c, Task::TupleMore);
        }
        let shape = self.shape;
        if c.pos != close {
            return self.p.fail(c, "unexpected token");
        }
        c.pos = close + 1;
        c.end = end;
        if allow_plus && self.p.op(c, "+") && shape != Shape::Other {
            return self.push(c, Task::PlusBounds);
        }
        Ok(())
    }

    fn tuple_more(&mut self, c: &mut Cur) -> Result<(), Error> {
        if c.done() {
            return Ok(());
        }
        self.push(c, Task::ParenArgs { first: false })?;
        self.push(c, Task::Type { allow_plus: true })
    }

    fn slice_rest(&mut self, c: &mut Cur) {
        if self.p.eat_op(c, ";") {
            self.p.queue_range(Unit::Expr, c.pos..c.end);
            c.pos = c.end;
        }
    }

    fn plus_bounds(&mut self, c: &mut Cur) -> Result<(), Error> {
        if !self.p.eat_op(c, "+") {
            return Ok(());
        }
        self.push(c, Task::PlusBounds)?;
        self.push(
            c,
            Task::Bound {
                precise: false,
                allow_const: false,
            },
        )
    }

    fn fn_pointer(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.p.eat_kw(c, "unsafe");
        if self.p.eat_kw(c, "extern") && self.p.literal_at(c, c.pos) == Some(LitKind::Str) {
            c.pos += 1;
        }
        self.p.expect_kw(c, "fn")?;
        if !self.p.group(c, Delim::Paren) {
            return self.p.fail(c, "expected parentheses");
        }
        let open = c.pos;
        self.push(c, Task::ReturnType)?;
        self.enter(c, open)?;
        self.push(c, Task::FnArgs { first: true })
    }

    fn return_type(&mut self, c: &mut Cur) -> Result<(), Error> {
        if self.p.eat_op(c, "->") {
            self.push(c, Task::Shape(Shape::Other))?;
            return self.push(c, Task::Type { allow_plus: false });
        }
        Ok(())
    }

    fn fn_args(&mut self, c: &mut Cur, first: bool) -> Result<(), Error> {
        if c.done() {
            return Ok(());
        }
        if !first {
            self.p.expect_op(c, ",")?;
            if c.done() {
                return Ok(());
            }
        }
        self.p.outer_attrs(c)?;
        let named = (self.p.ident(c) || self.p.kw(c, "_"))
            && self.p.op_n(c, 1, ":")
            && !self.p.op_n(c, 1, "::");
        if self.p.op(c, "...") || named && self.p.op_at(c, c.pos + 2, "...") {
            if named {
                c.pos += 2;
            }
            c.pos += 3;
            self.p.eat_op(c, ",");
            return self.p.expect_end(c);
        }
        if self.p.kw(c, "self") || self.p.kw(c, "mut") && self.p.kw_n(c, 1, "self") {
            return self
                .p
                .fail(c, "unsupported syntax: `self` in a function pointer");
        }
        if named {
            c.pos += 2;
        }
        self.push(c, Task::FnArgs { first: false })?;
        self.push(c, Task::Type { allow_plus: true })
    }

    fn path_begin(&mut self, c: &mut Cur, style: Style) -> Result<(), Error> {
        self.paths.push(PathInfo::default());
        self.push(c, Task::PathDone)?;
        if self.p.eat_op(c, "<") {
            self.push(c, Task::QselfType { style })?;
            let start = c.pos;
            if let Some(path) = self.paths.last_mut() {
                path.qself = Some(start..start);
            }
            return self.push(c, Task::Type { allow_plus: true });
        }
        if self.p.eat_op(c, "::")
            && let Some(path) = self.paths.last_mut()
        {
            path.leading_colon = true;
        }
        self.segment(c, style, false)
    }

    fn qself_type(&mut self, c: &mut Cur, style: Style) -> Result<(), Error> {
        let end = c.pos;
        if let Some(path) = self.paths.last_mut()
            && let Some(range) = path.qself.as_mut()
        {
            range.end = end;
        }
        if self.p.eat_kw(c, "as") {
            self.push(c, Task::QselfTrait { style })?;
            return self.plain_path(c);
        }
        self.p.expect_op(c, ">")?;
        self.p.expect_op(c, "::")?;
        self.segment(c, style, true)
    }

    fn qself_trait(&mut self, c: &mut Cur, style: Style) -> Result<(), Error> {
        let trait_path = self.finished.take().unwrap_or_default();
        if let Some(path) = self.paths.last_mut() {
            if path.segments.len() + trait_path.segments.len() > LIST_ITEMS_MAX {
                return self.p.fail(c, "a path with too many segments");
            }
            path.segments.extend(trait_path.segments);
        }
        self.p.expect_op(c, ">")?;
        self.p.expect_op(c, "::")?;
        self.segment(c, style, true)
    }

    fn segment(&mut self, c: &mut Cur, style: Style, qpath: bool) -> Result<(), Error> {
        let bare = ["super", "self", "crate", "try"]
            .iter()
            .any(|keyword| self.p.kw(c, keyword));
        if !(bare || self.p.kw(c, "Self") || self.p.ident(c)) {
            return self.p.fail(c, "expected a path segment");
        }
        let at = c.pos;
        c.pos += 1;
        let args = !bare
            && (style == Style::Type
                && self.p.op(c, "<")
                && !self.p.op(c, "<=")
                && !self.p.op(c, "<<=")
                || self.p.op(c, "::") && self.p.op_at(c, c.pos + 2, "<"));
        if let Some(path) = self.paths.last_mut() {
            if path.segments.len() == LIST_ITEMS_MAX {
                return self.p.fail(c, "a path with too many segments");
            }
            path.segments.push(at);
            path.args |= args;
            path.last_args = args;
        }
        self.push(c, Task::Segments { style, qpath })?;
        if args {
            self.p.eat_op(c, "::");
            self.p.expect_op(c, "<")?;
            self.push(c, Task::Args)?;
        }
        Ok(())
    }

    fn segments(&mut self, c: &mut Cur, style: Style, qpath: bool) -> Result<(), Error> {
        let more = if qpath {
            self.p.op(c, "::")
        } else {
            self.p.op(c, "::") && !self.p.group_at(c, c.pos + 2, Delim::Paren)
        };
        if !more {
            return Ok(());
        }
        c.pos += 2;
        self.segment(c, style, qpath)
    }

    fn path_macro(&mut self, c: &mut Cur, allow_plus: bool, lifetimes: bool) -> Result<(), Error> {
        let path = self.finished.take().unwrap_or_default();
        self.shape = Shape::Other;
        if path.qself.is_some() {
            return Ok(());
        }
        if self.p.op(c, "!") && !self.p.op(c, "!=") && !path.args {
            c.pos += 1;
            if !self.p.any_group(c) {
                return self.p.fail(c, "expected a macro body");
            }
            let open = c.pos;
            self.p.macro_node(&path.segments, open);
            c.pos = self.p.close_of(open) + 1;
            return Ok(());
        }
        if lifetimes || allow_plus && self.p.op(c, "+") {
            if allow_plus {
                self.traits.push(true);
                self.push(
                    c,
                    Task::Bounds(BoundsTask {
                        allow_plus: true,
                        precise: false,
                        allow_const: false,
                        trait_seen: true,
                    }),
                )?;
            }
            return Ok(());
        }
        let single = !path.leading_colon && path.segments.len() == 1;
        self.shape = if single {
            Shape::SinglePath
        } else {
            Shape::PlainPath
        };
        Ok(())
    }

    fn args(&mut self, c: &mut Cur) -> Result<(), Error> {
        if self.p.eat_op(c, ">") {
            return Ok(());
        }
        if self.p.lifetime_at(c, c.pos) && !self.p.op_at(c, c.pos + 1, "+") {
            c.pos += 1;
            return self.after_arg(c);
        }
        if self.p.lit(c) || self.p.group(c, Delim::Brace) {
            self.p.const_argument(c)?;
            return self.after_arg(c);
        }
        self.push(c, Task::ArgAfterType)?;
        self.push(c, Task::Type { allow_plus: true })
    }

    fn after_arg(&mut self, c: &mut Cur) -> Result<(), Error> {
        if self.p.eat_op(c, ">") {
            return Ok(());
        }
        self.p.expect_op(c, ",")?;
        self.push(c, Task::Args)
    }

    fn arg_after_type(&mut self, c: &mut Cur) -> Result<(), Error> {
        let single = self.shape == Shape::SinglePath;
        self.shape = Shape::Other;
        if single && self.p.eat_op(c, "=") {
            if self.p.lit(c) || self.p.group(c, Delim::Brace) {
                self.p.const_argument(c)?;
                return self.after_arg(c);
            }
            self.push(c, Task::AfterArg)?;
            return self.push(c, Task::Type { allow_plus: true });
        }
        if single && self.p.eat_op(c, ":") {
            return self.push(c, Task::ConstraintBounds);
        }
        self.after_arg(c)
    }

    fn constraint_bounds(&mut self, c: &mut Cur) -> Result<(), Error> {
        if self.p.op(c, ",") || self.p.op(c, ">") {
            return self.after_arg(c);
        }
        self.push(c, Task::ConstraintMore)?;
        self.push(
            c,
            Task::Bound {
                precise: false,
                allow_const: true,
            },
        )
    }

    fn bounds(&mut self, c: &mut Cur, task: BoundsTask) -> Result<(), Error> {
        let BoundsTask {
            allow_plus,
            precise,
            allow_const,
            trait_seen,
        } = task;
        let popped = self.traits.pop().unwrap_or(false);
        let seen = trait_seen || popped;
        let more = allow_plus && self.p.op(c, "+");
        if more {
            c.pos += 1;
        }
        if !more || !self.p.can_start_bound(c, allow_const) {
            if !seen {
                return self.p.fail(c, "at least one trait is required");
            }
            self.shape = Shape::Other;
            return Ok(());
        }
        self.traits.push(seen);
        self.push(
            c,
            Task::Bounds(BoundsTask {
                allow_plus,
                precise,
                allow_const,
                trait_seen: false,
            }),
        )?;
        self.push(
            c,
            Task::Bound {
                precise,
                allow_const,
            },
        )
    }

    fn bound(&mut self, c: &mut Cur, precise: bool, allow_const: bool) -> Result<(), Error> {
        if self.p.lifetime_at(c, c.pos) {
            c.pos += 1;
            return Ok(());
        }
        if self.p.kw(c, "use") {
            if !precise {
                return self
                    .p
                    .fail(c, "`use<...>` precise capturing syntax is not allowed here");
            }
            return self.precise_capture(c);
        }
        if let Some(seen) = self.traits.last_mut() {
            *seen = true;
        }
        if self.p.group(c, Delim::Paren) {
            let open = c.pos;
            self.enter(c, open)?;
        }
        let had_for = self.p.kw(c, "for");
        if had_for {
            self.p.bound_lifetimes(c)?;
        }
        if self.p.group(c, Delim::Bracket) || self.p.kw(c, "const") {
            let message = if allow_const {
                "unsupported syntax: a `const` trait bound"
            } else {
                "`const` is not allowed here"
            };
            return self.p.fail(c, message);
        }
        if self.p.eat_op(c, "?") {
            if had_for {
                return self.p.fail(
                    c,
                    "`for<...>` binder not allowed with `?` trait polarity modifier",
                );
            }
            if self.p.kw(c, "for") {
                self.p.bound_lifetimes(c)?;
            }
        }
        self.push(c, Task::TraitBoundAfterPath)?;
        self.plain_path(c)
    }

    fn plain_path(&mut self, c: &mut Cur) -> Result<(), Error> {
        if self.p.op(c, "<") {
            return self.p.fail(c, "expected identifier");
        }
        self.path_begin(c, Style::Type)
    }

    fn precise_capture(&mut self, c: &mut Cur) -> Result<(), Error> {
        c.pos += 1;
        self.p.expect_op(c, "<")?;
        let mut count = 0;
        // Bound: at most LIST_ITEMS_MAX parameters, each consuming tokens.
        loop {
            count += 1;
            if count > LIST_ITEMS_MAX {
                return self.p.fail(c, "too many parameters");
            }
            if self.p.lifetime_at(c, c.pos) || self.p.ident(c) || self.p.kw(c, "Self") {
                c.pos += 1;
            } else if self.p.op(c, ">") {
                break;
            } else {
                return self.p.fail(c, "expected a captured parameter");
            }
            if self.p.op(c, ">") {
                break;
            }
            self.p.expect_op(c, ",")?;
        }
        self.p.expect_op(c, ">")
    }

    fn trait_bound_after_path(&mut self, c: &mut Cur) -> Result<(), Error> {
        let last_args = self.finished.take().is_some_and(|path| path.last_args);
        self.shape = Shape::Other;
        let parenthesized = self.p.group(c, Delim::Paren)
            || self.p.op(c, "::") && self.p.group_at(c, c.pos + 2, Delim::Paren);
        if !last_args && parenthesized {
            self.p.eat_op(c, "::");
            let open = c.pos;
            self.push(c, Task::ReturnType)?;
            self.enter(c, open)?;
            return self.push(c, Task::ParenArgs { first: true });
        }
        Ok(())
    }

    fn paren_args(&mut self, c: &mut Cur, first: bool) -> Result<(), Error> {
        if c.done() {
            return Ok(());
        }
        if !first {
            self.p.expect_op(c, ",")?;
            if c.done() {
                return Ok(());
            }
        }
        self.push(c, Task::ParenArgs { first: false })?;
        self.push(c, Task::Type { allow_plus: true })
    }
}
