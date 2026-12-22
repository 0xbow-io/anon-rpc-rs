use super::{
    Cur, Delim, Error, Kind, LitKind, NodeKind, Parser, Receiver, Unit,
    lit::is_index,
    ty::{PathInfo, Style},
};

const EXPR_FRAMES_MAX: usize = 4096;
const EXPR_STEPS_MAX: usize = 1 << 22;
const TRAILERS_MAX: usize = 1 << 16;
const STATEMENTS_MAX: usize = 1 << 20;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Prec {
    Jump,
    Assign,
    Range,
    Or,
    And,
    Compare,
    BitOr,
    BitXor,
    BitAnd,
    Shift,
    Sum,
    Product,
    Cast,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Shape {
    Range,
    Compare,
    BlockLike,
    Macro { brace: bool },
    Other,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Val {
    pub(crate) shape: Shape,
    recv: Receiver,
}

impl Val {
    const OTHER: Self = Self {
        shape: Shape::Other,
        recv: Receiver::Other,
    };
    const BLOCK: Self = Self {
        shape: Shape::BlockLike,
        recv: Receiver::Other,
    };
    const RANGE: Self = Self {
        shape: Shape::Range,
        recv: Receiver::Other,
    };
}

#[derive(Clone, Copy, Debug)]
enum Frame {
    UnaryThen {
        allow_struct: bool,
        base: Prec,
    },
    ParseExpr {
        allow_struct: bool,
        base: Prec,
    },
    AfterBinop {
        allow_struct: bool,
        base: Prec,
        compare: bool,
    },
    BinopRhs {
        allow_struct: bool,
        prec: Prec,
    },
    RhsLoop {
        allow_struct: bool,
        prec: Prec,
    },
    RhsAfter {
        allow_struct: bool,
        prec: Prec,
        cursor: usize,
    },
    Unary {
        allow_struct: bool,
    },
    AfterRef {
        raw: bool,
    },
    AfterUnary,
    Trailer {
        has_attrs: bool,
    },
    Atom {
        allow_struct: bool,
    },
    Ret(Val),
    IfStart,
    IfBody,
    WhileBody {
        keyword: usize,
    },
    ForBody,
    MatchBody,
    EarlyBoundary,
    EarlyAfter,
}

struct Exprs<'p, 's> {
    p: &'p mut Parser<'s>,
    frames: Vec<Frame>,
    ret: Val,
}

impl Parser<'_> {
    pub(crate) fn expr(&mut self, c: &mut Cur) -> Result<Val, Error> {
        Exprs::run(
            self,
            c,
            Frame::UnaryThen {
                allow_struct: true,
                base: Prec::Jump,
            },
        )
    }

    fn statement_expr(&mut self, c: &mut Cur) -> Result<Val, Error> {
        Exprs::run(self, c, Frame::EarlyBoundary)
    }

    pub(crate) fn whole_expr(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.expr(c)?;
        self.expect_end(c)
    }

    pub(crate) fn comma_exprs(&mut self, c: &mut Cur) -> Result<(), Error> {
        // Bound: each pass consumes an expression from a finite group.
        while !c.done() {
            self.expr(c)?;
            if c.done() {
                break;
            }
            self.expect_op(c, ",")?;
        }
        Ok(())
    }

    pub(crate) fn paren_or_tuple(&mut self, c: &mut Cur) -> Result<(), Error> {
        if c.done() {
            return Ok(());
        }
        self.expr(c)?;
        // Bound: each pass consumes an expression from a finite group.
        while !c.done() {
            self.expect_op(c, ",")?;
            if c.done() {
                break;
            }
            self.expr(c)?;
        }
        Ok(())
    }

    pub(crate) fn array_or_repeat(&mut self, c: &mut Cur) -> Result<(), Error> {
        if c.done() {
            return Ok(());
        }
        self.expr(c)?;
        if c.done() || self.op(c, ",") {
            return self.paren_or_tuple_rest(c);
        }
        if self.eat_op(c, ";") {
            return self.whole_expr(c);
        }
        self.fail(c, "expected `,` or `;`")
    }

    fn paren_or_tuple_rest(&mut self, c: &mut Cur) -> Result<(), Error> {
        // Bound: each pass consumes an expression from a finite group.
        while !c.done() {
            self.expect_op(c, ",")?;
            if c.done() {
                break;
            }
            self.expr(c)?;
        }
        Ok(())
    }

    pub(crate) fn struct_fields(&mut self, c: &mut Cur) -> Result<(), Error> {
        // Bound: each pass consumes a field from a finite group.
        while !c.done() {
            if self.eat_op(c, "..") {
                if !c.done() {
                    self.expr(c)?;
                }
                return self.expect_end(c);
            }
            self.outer_attrs(c)?;
            if self.literal_at(c, c.pos) == Some(LitKind::Int) {
                if !is_index(self.word(c.pos)) {
                    return self.fail(c, "expected unsuffixed integer");
                }
                c.pos += 1;
                self.expect_op(c, ":")?;
                self.expr(c)?;
            } else {
                let member = self.expect_ident(c)?;
                if self.op(c, ":") {
                    c.pos += 1;
                    self.expr(c)?;
                } else {
                    let start = self.segments.len();
                    self.segments.push(member);
                    self.node(
                        member,
                        NodeKind::Path {
                            qself: None,
                            segments: start..start + 1,
                        },
                    );
                }
            }
            if c.done() {
                break;
            }
            self.expect_op(c, ",")?;
        }
        Ok(())
    }

    pub(crate) fn match_arms(&mut self, c: &mut Cur) -> Result<(), Error> {
        // Bound: each pass consumes an arm from a finite group.
        while !c.done() {
            self.outer_attrs(c)?;
            self.pat_multi(c, true)?;
            if self.eat_kw(c, "if") {
                self.expr(c)?;
            }
            self.expect_op(c, "=>")?;
            let body = self.statement_expr(c)?;
            let requires_comma = !matches!(body.shape, Shape::BlockLike);
            if requires_comma && !c.done() {
                self.expect_op(c, ",")?;
            } else {
                self.eat_op(c, ",");
            }
        }
        Ok(())
    }

    pub(crate) fn block_statements(&mut self, c: &mut Cur) -> Result<(), Error> {
        let mut count = 0;
        // Bound: at most STATEMENTS_MAX statements, each consuming tokens.
        loop {
            count += 1;
            if count > STATEMENTS_MAX {
                return self.fail(c, "too many statements");
            }
            // Bound: each pass consumes one `;`.
            while self.eat_op(c, ";") {}
            if c.done() {
                return Ok(());
            }
            let requires_semi = self.statement(c)?;
            if c.done() {
                return Ok(());
            }
            if requires_semi {
                return self.fail(c, "unexpected token, expected `;`");
            }
        }
    }

    fn statement(&mut self, c: &mut Cur) -> Result<bool, Error> {
        let begin = c.pos;
        let attrs = self.outer_attrs(c)?;
        let mut ahead = *c;
        if let Ok(path) = self.mod_style_path(&mut ahead)
            && self.op(&ahead, "!")
        {
            let after = ahead.pos + 1;
            let item_macro = self.ident_at(&ahead, after) || self.kw_at(&ahead, after, "try");
            if item_macro {
                return self.stmt_item(c, begin, attrs).map(|()| false);
            }
            if self.group_at(&ahead, after, Delim::Brace) {
                let next = self.close_of(after) + 1;
                let trailer = self.op_at(&ahead, next, ".") && !self.op_at(&ahead, next, "..")
                    || self.op_at(&ahead, next, "?");
                if !trailer {
                    self.macro_node(&path, after);
                    c.pos = next;
                    self.eat_op(c, ";");
                    return Ok(false);
                }
            }
        }
        if self.kw(c, "let") {
            return self.stmt_local(c).map(|()| false);
        }
        if self.item_start(c) {
            return self.stmt_item(c, begin, attrs).map(|()| false);
        }
        let value = self.statement_expr(c)?;
        if self.eat_op(c, ";") {
            return Ok(false);
        }
        Ok(match value.shape {
            Shape::BlockLike => false,
            Shape::Macro { brace } => !brace,
            Shape::Range | Shape::Compare | Shape::Other => true,
        })
    }

    fn stmt_local(&mut self, c: &mut Cur) -> Result<(), Error> {
        c.pos += 1;
        let start = c.pos;
        self.pat_single(c)?;
        if self.op(c, ":") && !self.op(c, "::") {
            let binding = self.binding_of(start, c.pos);
            c.pos += 1;
            let ty_start = c.pos;
            self.ty(c, true)?;
            self.node(
                start,
                NodeKind::PatType {
                    binding,
                    ty: ty_start..c.pos,
                },
            );
        }
        if self.eat_op(c, "=") {
            self.expr(c)?;
            let trailing_brace = c.pos > 0
                && matches!(
                    self.tokens.get(c.pos - 1).map(|token| token.kind),
                    Some(Kind::Close(Delim::Brace))
                );
            if !trailing_brace && self.eat_kw(c, "else") {
                let open = self.expect_group(c, Delim::Brace)?;
                self.queue(Unit::BareBlock, open, None);
            }
        }
        self.expect_op(c, ";")
    }

    pub(crate) fn binding_of(&self, start: usize, end: usize) -> Option<usize> {
        let c = Cur { pos: start, end };
        let mut at = start;
        if self.kw_at(&c, at, "ref") {
            at += 1;
        }
        if self.kw_at(&c, at, "mut") {
            at += 1;
        }
        let named = self.ident_at(&c, at) || self.kw_at(&c, at, "self");
        (named && (at + 1 == end || self.op_at(&c, at + 1, "@"))).then_some(at)
    }

    pub(crate) fn expr_peek(&self, c: &Cur) -> bool {
        self.any_ident_at(c, c.pos) && !self.kw(c, "as")
            || self.any_group(c)
            || self.lit(c)
            || self.op(c, "!") && !self.op(c, "!=")
            || self.op(c, "-") && !self.op(c, "-=") && !self.op(c, "->")
            || self.op(c, "*") && !self.op(c, "*=")
            || self.op(c, "|") && !self.op(c, "|=")
            || self.op(c, "&") && !self.op(c, "&=")
            || self.op(c, "..")
            || self.op(c, "<") && !self.op(c, "<=") && !self.op(c, "<<=")
            || self.op(c, "::")
            || self.lifetime_at(c, c.pos)
            || self.pound_at(c, c.pos)
    }

    fn binop(&self, c: &Cur) -> Option<(usize, Prec)> {
        const THREE: [&str; 2] = ["<<=", ">>="];
        const TWO: [(&str, Prec); 14] = [
            ("+=", Prec::Assign),
            ("-=", Prec::Assign),
            ("*=", Prec::Assign),
            ("/=", Prec::Assign),
            ("%=", Prec::Assign),
            ("^=", Prec::Assign),
            ("&=", Prec::Assign),
            ("|=", Prec::Assign),
            ("&&", Prec::And),
            ("||", Prec::Or),
            ("<<", Prec::Shift),
            (">>", Prec::Shift),
            ("==", Prec::Compare),
            ("<=", Prec::Compare),
        ];
        const ONE: [(&str, Prec); 10] = [
            ("+", Prec::Sum),
            ("-", Prec::Sum),
            ("*", Prec::Product),
            ("/", Prec::Product),
            ("%", Prec::Product),
            ("^", Prec::BitXor),
            ("&", Prec::BitAnd),
            ("|", Prec::BitOr),
            ("<", Prec::Compare),
            (">", Prec::Compare),
        ];
        if THREE.iter().any(|op| self.op(c, op)) {
            return Some((3, Prec::Assign));
        }
        if let Some(&(_, prec)) = TWO.iter().find(|(op, _)| self.op(c, op)) {
            return Some((2, prec));
        }
        if self.op(c, "!=") || self.op(c, ">=") {
            return Some((2, Prec::Compare));
        }
        if self.op(c, "->") || self.op(c, "<-") {
            return None;
        }
        ONE.iter()
            .find(|(op, _)| self.op(c, op))
            .map(|&(_, prec)| (1, prec))
    }

    fn peek_prec(&self, c: &Cur) -> Prec {
        if let Some((_, prec)) = self.binop(c) {
            prec
        } else if self.op(c, "=") && !self.op(c, "=>") {
            Prec::Assign
        } else if self.op(c, "..") {
            Prec::Range
        } else if self.kw(c, "as") {
            Prec::Cast
        } else {
            Prec::Jump
        }
    }

    fn range_stop(&self, c: &Cur, allow_struct: bool) -> bool {
        const STOPS: [&str; 16] = [
            ",", ";", "?", "=>", "=", "+", "/", "%", "^", ">", "<=", "!=", "-=", "*=", "&=", "|=",
        ];
        c.done()
            || STOPS.iter().any(|op| self.op(c, op))
            || self.op(c, "<<=")
            || self.op(c, ".") && !self.op(c, "..")
            || !allow_struct && self.group(c, Delim::Brace)
            || self.kw(c, "as")
    }

    fn range_limits(&self, c: &mut Cur) -> Result<bool, Error> {
        if self.op(c, "..=") {
            c.pos += 3;
            return Ok(true);
        }
        if self.op(c, "...") {
            return self.fail(c, "expected `..` or `..=`");
        }
        self.expect_op(c, "..")?;
        Ok(false)
    }

    fn paren_receiver(&self, open: usize) -> Receiver {
        let mut c = self.inside(open);
        // Bound: each pass consumes a prefix token or enters a group of a finite file.
        loop {
            if self.op(&c, "&") {
                c.pos += 1;
                if self.kw_at(&c, c.pos, "raw")
                    && (self.kw_at(&c, c.pos + 1, "mut") || self.kw_at(&c, c.pos + 1, "const"))
                {
                    return Receiver::Other;
                }
                self.eat_kw(&mut c, "mut");
            } else if self.op(&c, "*") || self.op(&c, "!") || self.op(&c, "-") {
                c.pos += 1;
            } else if self.group(&c, Delim::Paren) && self.close_of(c.pos) + 1 == c.end {
                c = self.inside(c.pos);
            } else {
                break;
            }
        }
        let single = c.pos + 1 == c.end;
        if single && (self.ident(&c) || self.kw(&c, "Self")) {
            return Receiver::Local(c.pos);
        }
        Receiver::Other
    }
}

impl<'p, 's> Exprs<'p, 's> {
    fn run(p: &'p mut Parser<'s>, c: &mut Cur, frame: Frame) -> Result<Val, Error> {
        let mut machine = Exprs {
            p,
            frames: vec![frame],
            ret: Val::OTHER,
        };
        let mut steps = 0;
        // Bound: each step consumes tokens or pops a frame, at most EXPR_STEPS_MAX.
        while let Some(frame) = machine.frames.pop() {
            steps += 1;
            if steps > EXPR_STEPS_MAX {
                return machine.p.fail(c, "an expression too large to read");
            }
            machine.step(c, frame)?;
        }
        Ok(machine.ret)
    }

    fn push(&mut self, c: &Cur, frame: Frame) -> Result<(), Error> {
        if self.frames.len() >= EXPR_FRAMES_MAX {
            return self.p.fail(c, "an expression nested too deeply");
        }
        self.frames.push(frame);
        Ok(())
    }

    fn step(&mut self, c: &mut Cur, frame: Frame) -> Result<(), Error> {
        match frame {
            Frame::UnaryThen { allow_struct, base } => {
                self.push(c, Frame::ParseExpr { allow_struct, base })?;
                self.push(c, Frame::Unary { allow_struct })
            }
            Frame::ParseExpr { allow_struct, base } => self.parse_expr(c, allow_struct, base),
            Frame::AfterBinop {
                allow_struct,
                base,
                compare,
            } => {
                self.ret = if compare {
                    Val {
                        shape: Shape::Compare,
                        recv: Receiver::Other,
                    }
                } else {
                    Val::OTHER
                };
                self.push(c, Frame::ParseExpr { allow_struct, base })
            }
            Frame::BinopRhs { allow_struct, prec } => {
                self.push(c, Frame::RhsLoop { allow_struct, prec })?;
                self.push(c, Frame::Unary { allow_struct })
            }
            Frame::RhsLoop { allow_struct, prec } => self.rhs_loop(c, allow_struct, prec),
            Frame::RhsAfter {
                allow_struct,
                prec,
                cursor,
            } => {
                if c.pos == cursor {
                    return Ok(());
                }
                self.push(c, Frame::RhsLoop { allow_struct, prec })
            }
            Frame::Unary { allow_struct } => self.unary(c, allow_struct),
            Frame::AfterRef { raw } => {
                self.ret = Val {
                    shape: Shape::Other,
                    recv: if raw {
                        Receiver::Other
                    } else {
                        strip(self.ret.recv)
                    },
                };
                Ok(())
            }
            Frame::AfterUnary => {
                self.ret = Val {
                    shape: Shape::Other,
                    recv: strip(self.ret.recv),
                };
                Ok(())
            }
            other => self.step_more(c, other),
        }
    }

    fn step_more(&mut self, c: &mut Cur, frame: Frame) -> Result<(), Error> {
        match frame {
            Frame::Trailer { has_attrs } => {
                let value = self.trailer(c, self.ret)?;
                if has_attrs && value.shape == Shape::Range {
                    return self.p.fail(
                        c,
                        "attributes are not allowed on range expressions starting with `..`",
                    );
                }
                self.ret = value;
                Ok(())
            }
            Frame::Atom { allow_struct } => self.atom(c, allow_struct),
            Frame::Ret(value) => {
                self.ret = value;
                Ok(())
            }
            Frame::IfStart => {
                self.p.expect_kw(c, "if")?;
                self.push(c, Frame::IfBody)?;
                self.push(
                    c,
                    Frame::UnaryThen {
                        allow_struct: false,
                        base: Prec::Jump,
                    },
                )
            }
            Frame::IfBody => self.if_body(c),
            Frame::WhileBody { keyword } => {
                let open = self.p.expect_group(c, Delim::Brace)?;
                self.p.node(keyword, NodeKind::While { keyword, open });
                self.p.queue(Unit::Block, open, None);
                self.ret = Val::BLOCK;
                Ok(())
            }
            Frame::ForBody => self.block_body(c, Unit::Block),
            Frame::MatchBody => self.block_body(c, Unit::Arms),
            Frame::EarlyBoundary => self.early_boundary(c),
            Frame::EarlyAfter => self.early_after(c),
            _ => self.p.fail(c, "an expression reader state out of place"),
        }
    }

    fn block_body(&mut self, c: &mut Cur, unit: Unit) -> Result<(), Error> {
        let open = self.p.expect_group(c, Delim::Brace)?;
        self.p.queue(unit, open, None);
        self.ret = Val::BLOCK;
        Ok(())
    }

    fn parse_expr(&mut self, c: &mut Cur, allow_struct: bool, base: Prec) -> Result<(), Error> {
        let lhs = self.ret;
        if lhs.shape == Shape::Range {
            return Ok(());
        }
        if let Some((length, prec)) = self.p.binop(c) {
            if prec < base {
                return Ok(());
            }
            if prec == Prec::Compare && lhs.shape == Shape::Compare {
                return self.p.fail(c, "comparison operators cannot be chained");
            }
            c.pos += length;
            let compare = prec == Prec::Compare;
            self.push(
                c,
                Frame::AfterBinop {
                    allow_struct,
                    base,
                    compare,
                },
            )?;
            return self.push(c, Frame::BinopRhs { allow_struct, prec });
        }
        if Prec::Assign >= base && self.p.op(c, "=") && !self.p.op(c, "=>") {
            c.pos += 1;
            let compare = false;
            self.push(
                c,
                Frame::AfterBinop {
                    allow_struct,
                    base,
                    compare,
                },
            )?;
            return self.push(
                c,
                Frame::BinopRhs {
                    allow_struct,
                    prec: Prec::Assign,
                },
            );
        }
        if Prec::Range >= base && self.p.op(c, "..") {
            return self.range(c, allow_struct);
        }
        if Prec::Cast >= base && self.p.eat_kw(c, "as") {
            self.p.ty(c, false)?;
            self.check_cast(c)?;
            self.ret = Val::OTHER;
            return self.push(c, Frame::ParseExpr { allow_struct, base });
        }
        if self.p.op(c, "<-") {
            return self.p.fail(c, "unexpected operator `<-`");
        }
        Ok(())
    }

    fn range(&mut self, c: &mut Cur, allow_struct: bool) -> Result<(), Error> {
        let closed = self.p.range_limits(c)?;
        self.ret = Val::RANGE;
        if !closed && self.p.range_stop(c, allow_struct) {
            return Ok(());
        }
        self.push(c, Frame::Ret(Val::RANGE))?;
        self.push(
            c,
            Frame::BinopRhs {
                allow_struct,
                prec: Prec::Range,
            },
        )
    }

    fn check_cast(&self, c: &Cur) -> Result<(), Error> {
        let followed = self.p.op(c, ".") && !self.p.op(c, "..")
            || self.p.op(c, "?")
            || self.p.group(c, Delim::Bracket)
            || self.p.group(c, Delim::Paren);
        if followed {
            return self.p.fail(c, "casts cannot be followed by a trailer");
        }
        Ok(())
    }

    fn rhs_loop(&mut self, c: &mut Cur, allow_struct: bool, prec: Prec) -> Result<(), Error> {
        let next = self.p.peek_prec(c);
        if next > prec || next == prec && prec == Prec::Assign {
            let cursor = c.pos;
            self.push(
                c,
                Frame::RhsAfter {
                    allow_struct,
                    prec,
                    cursor,
                },
            )?;
            return self.push(
                c,
                Frame::ParseExpr {
                    allow_struct,
                    base: next,
                },
            );
        }
        Ok(())
    }

    fn unary(&mut self, c: &mut Cur, allow_struct: bool) -> Result<(), Error> {
        let attrs = self.expr_attrs(c)?;
        if self.p.eat_op(c, "&") {
            let raw =
                self.p.kw(c, "raw") && (self.p.kw_n(c, 1, "mut") || self.p.kw_n(c, 1, "const"));
            if raw {
                c.pos += 1;
            }
            let mutable = self.p.eat_kw(c, "mut");
            if raw && !mutable {
                self.p.expect_kw(c, "const")?;
            }
            self.push(c, Frame::AfterRef { raw })?;
            return self.push(c, Frame::Unary { allow_struct });
        }
        if self.p.op(c, "*") || self.p.op(c, "!") || self.p.op(c, "-") {
            c.pos += 1;
            self.push(c, Frame::AfterUnary)?;
            return self.push(c, Frame::Unary { allow_struct });
        }
        self.push(c, Frame::Trailer { has_attrs: attrs })?;
        self.push(c, Frame::Atom { allow_struct })
    }

    fn expr_attrs(&mut self, c: &mut Cur) -> Result<bool, Error> {
        Ok(!self.p.outer_attrs(c)?.is_empty())
    }

    fn trailer(&mut self, c: &mut Cur, mut value: Val) -> Result<Val, Error> {
        let mut count = 0;
        // Bound: at most TRAILERS_MAX trailers, each consuming tokens.
        loop {
            count += 1;
            if count > TRAILERS_MAX {
                return self.p.fail(c, "too many trailers");
            }
            if self.p.group(c, Delim::Paren) {
                let open = self.p.expect_group(c, Delim::Paren)?;
                self.p.queue(Unit::Args, open, None);
            } else if self.p.op(c, ".") && !self.p.op(c, "..") && value.shape != Shape::Range {
                c.pos += 1;
                self.member(c, value)?;
            } else if self.p.group(c, Delim::Bracket) {
                let open = self.p.expect_group(c, Delim::Bracket)?;
                self.p.queue(Unit::Expr, open, None);
            } else if self.p.op(c, "?") && value.shape != Shape::Range {
                c.pos += 1;
            } else {
                return Ok(value);
            }
            value = Val::OTHER;
        }
    }

    fn member(&mut self, c: &mut Cur, value: Val) -> Result<(), Error> {
        if self.p.literal_at(c, c.pos) == Some(LitKind::Float) {
            let text = self.p.word(c.pos);
            let trailing_dot = text.ends_with('.');
            let body = text.strip_suffix('.').unwrap_or(text);
            let valid = body.split('.').all(is_index);
            if !valid {
                return self.p.fail(c, "expected unsuffixed integer");
            }
            c.pos += 1;
            if !trailing_dot {
                return Ok(());
            }
        }
        if self.p.eat_kw(c, "await") {
            return Ok(());
        }
        if self.p.literal_at(c, c.pos) == Some(LitKind::Int) {
            if !is_index(self.p.word(c.pos)) {
                return self.p.fail(c, "expected unsuffixed integer");
            }
            c.pos += 1;
            return Ok(());
        }
        let method = self.p.expect_ident(c).map_err(|mut error| {
            "expected identifier or integer".clone_into(&mut error.message);
            error
        })?;
        let turbofish = self.p.op(c, "::");
        if turbofish {
            c.pos += 2;
            self.p.expect_op(c, "<")?;
            self.p.generic_args(c)?;
        }
        if turbofish || self.p.group(c, Delim::Paren) {
            let open = self.p.expect_group(c, Delim::Paren)?;
            self.p.node(
                method,
                NodeKind::MethodCall {
                    method,
                    receiver: value.recv,
                },
            );
            self.p.queue(Unit::Args, open, None);
        }
        Ok(())
    }

    fn atom(&mut self, c: &mut Cur, allow_struct: bool) -> Result<(), Error> {
        self.ret = Val::OTHER;
        if self.p.literal_at(c, c.pos).is_some() || self.p.kw(c, "true") || self.p.kw(c, "false") {
            c.pos += 1;
            return Ok(());
        }
        if self.p.kw(c, "async")
            && (self.p.group_n(c, 1, Delim::Brace)
                || self.p.kw_n(c, 1, "move") && self.p.group_n(c, 2, Delim::Brace))
        {
            c.pos += 1;
            self.p.eat_kw(c, "move");
            let open = self.p.expect_group(c, Delim::Brace)?;
            self.p.queue(Unit::BareBlock, open, None);
            return Ok(());
        }
        if self.p.kw(c, "try") && self.p.group_n(c, 1, Delim::Brace) {
            c.pos += 1;
            return self.block_body(c, Unit::BareBlock);
        }
        let closure = self.p.op(c, "|")
            || self.p.kw(c, "move")
            || self.p.kw(c, "for") && self.p.generics_not_qpath(c, c.pos + 1)
            || self.p.kw(c, "const") && !self.p.group_n(c, 1, Delim::Brace)
            || self.p.kw(c, "static")
            || self.p.kw(c, "async") && (self.p.op_n(c, 1, "|") || self.p.kw_n(c, 1, "move"));
        if closure {
            return self.closure(c, allow_struct);
        }
        if self.p.kw(c, "builtin") && self.p.op_n(c, 1, "#") {
            return self.p.fail(c, "unsupported syntax: `builtin #`");
        }
        let pathy = self.p.path_start(c)
            || self.p.kw(c, "try") && (self.p.op_n(c, 1, "!") || self.p.op_n(c, 1, "::"));
        if pathy {
            return self.path_atom(c, allow_struct);
        }
        if self.p.group(c, Delim::Paren) {
            let open = c.pos;
            self.ret.recv = self.p.paren_receiver(open);
            c.pos = self.p.close_of(open) + 1;
            self.p.queue(Unit::ParenOrTuple, open, None);
            return Ok(());
        }
        self.atom_keyword(c, allow_struct)
    }

    fn atom_keyword(&mut self, c: &mut Cur, allow_struct: bool) -> Result<(), Error> {
        if self.p.eat_kw(c, "break") {
            return self.jump(c, allow_struct, true);
        }
        if self.p.eat_kw(c, "continue") {
            if self.p.lifetime_at(c, c.pos) {
                c.pos += 1;
            }
            return Ok(());
        }
        if self.p.eat_kw(c, "return") || self.p.eat_kw(c, "yield") {
            return self.jump(c, true, false);
        }
        if self.p.kw(c, "become") {
            return self.p.fail(c, "unsupported syntax: `become`");
        }
        if self.p.group(c, Delim::Bracket) {
            let open = self.p.expect_group(c, Delim::Bracket)?;
            self.p.queue(Unit::ArrayOrRepeat, open, None);
            return Ok(());
        }
        if self.p.eat_kw(c, "let") {
            self.p.pat_multi(c, true)?;
            self.p.expect_op(c, "=")?;
            self.push(c, Frame::Ret(Val::OTHER))?;
            return self.push(
                c,
                Frame::UnaryThen {
                    allow_struct,
                    base: Prec::Compare,
                },
            );
        }
        if self.p.op(c, "..") {
            return self.range(c, allow_struct);
        }
        if self.p.eat_kw(c, "_") {
            return Ok(());
        }
        self.block_like(c)
    }

    fn block_like(&mut self, c: &mut Cur) -> Result<(), Error> {
        if self.p.lifetime_at(c, c.pos) {
            c.pos += 1;
            self.p.expect_op(c, ":")?;
            let labeled = self.p.kw(c, "while")
                || self.p.kw(c, "for")
                || self.p.kw(c, "loop")
                || self.p.group(c, Delim::Brace);
            if !labeled {
                return self.p.fail(c, "expected loop or block expression");
            }
        }
        if self.p.kw(c, "if") {
            return self.push(c, Frame::IfStart);
        }
        if self.p.kw(c, "while") {
            let keyword = c.pos;
            c.pos += 1;
            self.push(c, Frame::WhileBody { keyword })?;
            return self.cond(c);
        }
        if self.p.eat_kw(c, "for") {
            self.p.pat_multi(c, true)?;
            self.p.expect_kw(c, "in")?;
            self.push(c, Frame::ForBody)?;
            return self.cond(c);
        }
        if self.p.kw(c, "loop") {
            let keyword = c.pos;
            c.pos += 1;
            let open = self.p.expect_group(c, Delim::Brace)?;
            self.p.node(keyword, NodeKind::Loop { keyword, open });
            self.p.queue(Unit::Block, open, None);
            self.ret = Val::BLOCK;
            return Ok(());
        }
        if self.p.eat_kw(c, "match") {
            self.push(c, Frame::MatchBody)?;
            return self.cond(c);
        }
        if self.p.eat_kw(c, "unsafe") || self.p.eat_kw(c, "const") || self.p.group(c, Delim::Brace)
        {
            return self.block_body(c, Unit::Block);
        }
        self.p.fail(c, "expected an expression")
    }

    fn cond(&mut self, c: &Cur) -> Result<(), Error> {
        self.push(
            c,
            Frame::UnaryThen {
                allow_struct: false,
                base: Prec::Jump,
            },
        )
    }

    fn if_body(&mut self, c: &mut Cur) -> Result<(), Error> {
        let open = self.p.expect_group(c, Delim::Brace)?;
        self.p.queue(Unit::BareBlock, open, None);
        self.ret = Val::BLOCK;
        if !self.p.eat_kw(c, "else") {
            return Ok(());
        }
        if self.p.kw(c, "if") {
            return self.push(c, Frame::IfStart);
        }
        if self.p.group(c, Delim::Brace) {
            return self.block_body(c, Unit::BareBlock);
        }
        self.p.fail(c, "expected `if` or curly braces")
    }

    fn jump(&mut self, c: &mut Cur, allow_struct: bool, label: bool) -> Result<(), Error> {
        if label && self.p.lifetime_at(c, c.pos) {
            c.pos += 1;
            if self.p.op(c, ":") && !self.p.op(c, "::") {
                return self.p.fail(c, "parentheses required");
            }
        }
        if self.p.expr_peek(c) && (allow_struct || !self.p.group(c, Delim::Brace)) {
            self.push(c, Frame::Ret(Val::OTHER))?;
            return self.push(
                c,
                Frame::UnaryThen {
                    allow_struct: true,
                    base: Prec::Jump,
                },
            );
        }
        Ok(())
    }

    fn path_atom(&mut self, c: &mut Cur, allow_struct: bool) -> Result<(), Error> {
        let at = c.pos;
        let path: PathInfo = self.p.path(c, Style::Expr)?;
        if path.qself.is_none() && self.p.op(c, "!") && !self.p.op(c, "!=") && !path.args {
            c.pos += 1;
            if !self.p.any_group(c) {
                return self.p.fail(c, "expected a macro body");
            }
            let open = c.pos;
            let brace = self.p.group(c, Delim::Brace);
            self.p.macro_node(&path.segments, open);
            c.pos = self.p.close_of(open) + 1;
            self.ret.shape = Shape::Macro { brace };
            return Ok(());
        }
        if allow_struct && self.p.group(c, Delim::Brace) {
            let open = self.p.expect_group(c, Delim::Brace)?;
            self.p.queue(Unit::StructLit, open, None);
            return Ok(());
        }
        let single =
            path.qself.is_none() && !path.leading_colon && !path.args && path.segments.len() == 1;
        if let (true, Some(&segment)) = (single, path.segments.first()) {
            self.ret.recv = if self.p.word(segment) == "self" {
                Receiver::SelfValue
            } else {
                Receiver::Local(segment)
            };
        }
        self.p.path_node(at, path);
        Ok(())
    }

    fn closure(&mut self, c: &mut Cur, allow_struct: bool) -> Result<(), Error> {
        if self.p.kw(c, "for") {
            self.p.bound_lifetimes(c)?;
        }
        self.p.eat_kw(c, "const");
        self.p.eat_kw(c, "async");
        self.p.eat_kw(c, "move");
        self.p.expect_op(c, "|")?;
        // Bound: each pass consumes a parameter from a finite closure head.
        while !self.p.op(c, "|") {
            self.closure_arg(c)?;
            if self.p.op(c, "|") {
                break;
            }
            self.p.expect_op(c, ",")?;
        }
        self.p.expect_op(c, "|")?;
        if self.p.eat_op(c, "->") {
            self.p.ty(c, true)?;
            let open = self.p.expect_group(c, Delim::Brace)?;
            self.p.queue(Unit::BareBlock, open, None);
            return Ok(());
        }
        self.push(c, Frame::Ret(Val::OTHER))?;
        self.push(
            c,
            Frame::UnaryThen {
                allow_struct,
                base: Prec::Jump,
            },
        )
    }

    fn closure_arg(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.p.outer_attrs(c)?;
        let start = c.pos;
        self.p.pat_single(c)?;
        if self.p.op(c, ":") && !self.p.op(c, "::") {
            let binding = self.p.binding_of(start, c.pos);
            c.pos += 1;
            let ty_start = c.pos;
            self.p.ty(c, true)?;
            self.p.node(
                start,
                NodeKind::PatType {
                    binding,
                    ty: ty_start..c.pos,
                },
            );
        }
        Ok(())
    }

    fn early_boundary(&mut self, c: &mut Cur) -> Result<(), Error> {
        self.expr_attrs(c)?;
        let p = &*self.p;
        let block_like = p.kw(c, "if")
            || p.kw(c, "while")
            || p.kw(c, "for") && !p.generics_not_qpath(c, c.pos + 1)
            || p.kw(c, "loop")
            || p.kw(c, "match")
            || p.kw(c, "try") && p.group_n(c, 1, Delim::Brace)
            || p.kw(c, "unsafe")
            || p.kw(c, "const") && p.group_n(c, 1, Delim::Brace)
            || p.group(c, Delim::Brace)
            || p.lifetime_at(c, c.pos);
        self.push(c, Frame::EarlyAfter)?;
        if block_like {
            if self.p.kw(c, "try") {
                c.pos += 1;
                return self.block_body(c, Unit::BareBlock);
            }
            return self.block_like(c);
        }
        self.push(c, Frame::Unary { allow_struct: true })
    }

    fn early_after(&mut self, c: &mut Cur) -> Result<(), Error> {
        let allow_struct = true;
        let base = Prec::Jump;
        if self.ret.shape != Shape::BlockLike {
            return self.push(c, Frame::ParseExpr { allow_struct, base });
        }
        if self.p.op(c, ".") && !self.p.op(c, "..") || self.p.op(c, "?") {
            self.ret = self.trailer(c, self.ret)?;
            return self.push(c, Frame::ParseExpr { allow_struct, base });
        }
        Ok(())
    }
}

fn strip(receiver: Receiver) -> Receiver {
    match receiver {
        Receiver::Local(token) => Receiver::Local(token),
        Receiver::SelfValue | Receiver::Other => Receiver::Other,
    }
}
