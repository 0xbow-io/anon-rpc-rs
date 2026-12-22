use super::{
    Cur, Delim, Error, NodeKind, Parser,
    ty::{PathInfo, Style},
};

const PAT_TASKS_MAX: usize = 4096;
const PAT_STEPS_MAX: usize = 1 << 22;

#[derive(Clone, Copy, PartialEq, Eq)]
enum List {
    Tuple,
    Slice,
    Fields,
}

#[derive(Clone, Copy)]
enum Task {
    Multi { leading_vert: bool },
    Single,
    OrMore,
    Exit { close: usize, end: usize },
    Item(List),
    Sep(List),
    ClearHalf,
}

struct Pats<'p, 's> {
    p: &'p mut Parser<'s>,
    tasks: Vec<Task>,
    half_range: bool,
}

impl Parser<'_> {
    pub(crate) fn pat_single(&mut self, c: &mut Cur) -> Result<(), Error> {
        Pats::run(self, c, Task::Single)
    }

    pub(crate) fn pat_multi(&mut self, c: &mut Cur, leading_vert: bool) -> Result<(), Error> {
        Pats::run(self, c, Task::Multi { leading_vert })
    }

    fn range_bound(&mut self, c: &mut Cur) -> Result<bool, Error> {
        let stop = c.done()
            || self.op(c, "|")
            || self.op(c, "=")
            || self.op(c, ":") && !self.op(c, "::")
            || self.op(c, ",")
            || self.op(c, ";")
            || self.kw(c, "if");
        if stop {
            return Ok(false);
        }
        if let Some(length) = self.lit_len_at(c, c.pos) {
            c.pos += length;
            return Ok(true);
        }
        if self.kw(c, "const") {
            return self.fail(c, "unsupported syntax: a `const` block pattern");
        }
        if self.path_start(c) {
            let at = c.pos;
            let path = self.path(c, Style::Expr)?;
            self.path_node(at, path);
            return Ok(true);
        }
        self.fail(c, "expected a range bound")
    }

    fn range_rest(&mut self, c: &mut Cur) -> Result<(), Error> {
        let closed = if self.op(c, "..=") || self.op(c, "...") {
            c.pos += 3;
            true
        } else {
            self.expect_op(c, "..")?;
            false
        };
        let end = self.range_bound(c)?;
        if closed && !end {
            return self.fail(c, "expected range upper bound");
        }
        Ok(())
    }
}

impl<'p, 's> Pats<'p, 's> {
    fn run(p: &'p mut Parser<'s>, c: &mut Cur, task: Task) -> Result<(), Error> {
        let mut machine = Pats {
            p,
            tasks: vec![task],
            half_range: false,
        };
        let mut steps = 0;
        // Bound: each step consumes tokens or pops a task, at most PAT_STEPS_MAX.
        while let Some(task) = machine.tasks.pop() {
            steps += 1;
            if steps > PAT_STEPS_MAX {
                return machine.p.fail(c, "a pattern too large to read");
            }
            machine.step(c, task)?;
        }
        Ok(())
    }

    fn push(&mut self, c: &Cur, task: Task) -> Result<(), Error> {
        if self.tasks.len() == PAT_TASKS_MAX {
            return self.p.fail(c, "a pattern nested too deeply");
        }
        self.tasks.push(task);
        Ok(())
    }

    fn enter(&mut self, c: &mut Cur, list: List) -> Result<(), Error> {
        let open = c.pos;
        let close = self.p.close_of(open);
        self.push(c, Task::Exit { close, end: c.end })?;
        self.push(c, Task::Item(list))?;
        c.pos = open + 1;
        c.end = close;
        Ok(())
    }

    fn step(&mut self, c: &mut Cur, task: Task) -> Result<(), Error> {
        match task {
            Task::Multi { leading_vert } => {
                if leading_vert {
                    self.eat_vert(c);
                }
                self.push(c, Task::OrMore)?;
                self.single(c)
            }
            Task::Single => self.single(c),
            Task::OrMore => {
                if self.vert(c) {
                    c.pos += 1;
                    self.push(c, Task::ClearHalf)?;
                    self.push(c, Task::OrMore)?;
                    return self.single(c);
                }
                Ok(())
            }
            Task::Exit { close, end } => {
                if c.pos != close {
                    return self.p.fail(c, "unexpected token");
                }
                c.pos = close + 1;
                c.end = end;
                self.half_range = false;
                Ok(())
            }
            Task::Item(list) => self.item(c, list),
            Task::ClearHalf => {
                self.half_range = false;
                Ok(())
            }
            Task::Sep(list) => {
                if list == List::Slice && self.half_range {
                    return self.p.fail(
                        c,
                        "range pattern is not allowed unparenthesized inside slice pattern",
                    );
                }
                if c.done() {
                    return Ok(());
                }
                self.p.expect_op(c, ",")?;
                self.push(c, Task::Item(list))
            }
        }
    }

    fn vert(&self, c: &Cur) -> bool {
        self.p.op(c, "|") && !self.p.op(c, "||") && !self.p.op(c, "|=")
    }

    fn eat_vert(&self, c: &mut Cur) {
        if self.p.op(c, "|") {
            c.pos += 1;
        }
    }

    fn item(&mut self, c: &mut Cur, list: List) -> Result<(), Error> {
        if c.done() {
            return Ok(());
        }
        self.push(c, Task::Sep(list))?;
        if list == List::Fields {
            return self.field(c);
        }
        self.push(c, Task::Multi { leading_vert: true })
    }

    fn field(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.p.outer_attrs(c)?;
        if self.p.op(c, "..") {
            c.pos += 2;
            self.tasks.pop();
            return self.p.expect_end(c);
        }
        if self.p.kw(c, "box") {
            return self.p.fail(c, "unsupported syntax: a `box` pattern");
        }
        let by_ref = self.p.eat_kw(c, "ref");
        let mutable = self.p.eat_kw(c, "mut");
        let unnamed = self.p.literal_at(c, c.pos) == Some(super::LitKind::Int);
        if unnamed && !(by_ref || mutable) {
            if !super::lit::is_index(self.p.word(c.pos)) {
                return self.p.fail(c, "expected unsuffixed integer");
            }
            c.pos += 1;
            self.p.expect_op(c, ":")?;
            return self.push(c, Task::Multi { leading_vert: true });
        }
        let member = self.p.expect_ident(c)?;
        if !(by_ref || mutable) && self.p.op(c, ":") && !self.p.op(c, "::") {
            c.pos += 1;
            return self.push(c, Task::Multi { leading_vert: true });
        }
        if !(by_ref || mutable) && self.p.op(c, "::") {
            return self.p.fail(c, "expected `,`");
        }
        self.p.node(member, NodeKind::PatIdent(member));
        Ok(())
    }

    fn single(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.half_range = false;
        let p = &*self.p;
        let pathy = p.ident(c)
            && (p.op_n(c, 1, "::")
                || p.op_n(c, 1, "!")
                || p.group_n(c, 1, Delim::Brace)
                || p.group_n(c, 1, Delim::Paren)
                || p.op_n(c, 1, ".."))
            || p.kw(c, "self") && p.op_n(c, 1, "::")
            || p.op(c, "::")
            || p.op(c, "<")
            || p.kw(c, "Self")
            || p.kw(c, "super")
            || p.kw(c, "crate");
        if pathy {
            return self.path_like(c);
        }
        if self.p.eat_kw(c, "_") {
            return Ok(());
        }
        if self.p.kw(c, "box") {
            return self.p.fail(c, "unsupported syntax: a `box` pattern");
        }
        if self.p.op(c, "-") || self.p.lit(c) || self.p.kw(c, "const") {
            return self.lit_or_range(c);
        }
        if self.p.kw(c, "ref") || self.p.kw(c, "mut") || self.p.kw(c, "self") || self.p.ident(c) {
            return self.ident(c);
        }
        self.single_rest(c)
    }

    fn single_rest(&mut self, c: &mut Cur) -> Result<(), Error> {
        if self.p.eat_op(c, "&") {
            self.p.eat_kw(c, "mut");
            self.push(c, Task::ClearHalf)?;
            return self.push(c, Task::Single);
        }
        if self.p.group(c, Delim::Paren) {
            return self.enter(c, List::Tuple);
        }
        if self.p.group(c, Delim::Bracket) {
            return self.enter(c, List::Slice);
        }
        if self.p.op(c, "..") && !self.p.op(c, "...") {
            let closed = self.p.op(c, "..=");
            c.pos += if closed { 3 } else { 2 };
            let end = self.p.range_bound(c)?;
            if closed && !end {
                return self.p.fail(c, "expected range upper bound");
            }
            self.half_range = end;
            return Ok(());
        }
        self.p.fail(c, "expected a pattern")
    }

    fn ident(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.p.eat_kw(c, "ref");
        self.p.eat_kw(c, "mut");
        let at = if self.p.kw(c, "self") {
            c.pos += 1;
            c.pos - 1
        } else {
            self.p.expect_ident(c)?
        };
        self.p.node(at, NodeKind::PatIdent(at));
        if self.p.eat_op(c, "@") {
            self.push(c, Task::ClearHalf)?;
            return self.push(c, Task::Single);
        }
        Ok(())
    }

    fn lit_or_range(&mut self, c: &mut Cur) -> Result<(), Error> {
        if !self.p.range_bound(c)? {
            return self.p.fail(c, "expected a pattern");
        }
        if self.p.op(c, "..") {
            let half = !self.end_follows(c);
            self.p.range_rest(c)?;
            self.half_range = half;
        }
        Ok(())
    }

    fn end_follows(&self, c: &Cur) -> bool {
        let skip = if self.p.op(c, "..=") || self.p.op(c, "...") {
            3
        } else {
            2
        };
        let after = Cur {
            pos: c.pos + skip,
            end: c.end,
        };
        !(after.done()
            || self.p.op(&after, "|")
            || self.p.op(&after, "=")
            || self.p.op(&after, ":") && !self.p.op(&after, "::")
            || self.p.op(&after, ",")
            || self.p.op(&after, ";")
            || self.p.kw(&after, "if"))
    }

    fn path_like(&mut self, c: &mut Cur) -> Result<(), Error> {
        let at = c.pos;
        let path: PathInfo = self.p.path(c, Style::Expr)?;
        let mod_style = path.qself.is_none() && !path.args;
        if path.qself.is_none() && self.p.op(c, "!") && !self.p.op(c, "!=") && mod_style {
            c.pos += 1;
            if !self.p.any_group(c) {
                return self.p.fail(c, "expected a macro body");
            }
            let open = c.pos;
            self.p.macro_node(&path.segments, open);
            c.pos = self.p.close_of(open) + 1;
            return Ok(());
        }
        if self.p.group(c, Delim::Brace) {
            return self.enter(c, List::Fields);
        }
        if self.p.group(c, Delim::Paren) {
            return self.enter(c, List::Tuple);
        }
        let range = self.p.op(c, "..");
        let half = range && !self.end_follows(c);
        self.p.path_node(at, path);
        if range {
            self.p.range_rest(c)?;
            self.half_range = half;
        }
        Ok(())
    }
}
