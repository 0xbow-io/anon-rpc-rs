use super::{Cur, Delim, Error, Kind, LitKind, Parser};

const KEYWORDS: &[&str] = &[
    "_", "abstract", "as", "async", "await", "become", "box", "break", "const", "continue",
    "crate", "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "if", "impl",
    "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref",
    "return", "Self", "self", "static", "struct", "super", "trait", "true", "try", "type",
    "typeof", "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
];

impl Cur {
    pub(crate) fn done(&self) -> bool {
        self.pos >= self.end
    }
}

impl Parser<'_> {
    pub(crate) fn kind(&self, c: &Cur, at: usize) -> Option<Kind> {
        if at >= c.end {
            return None;
        }
        self.tokens.get(at).map(|token| token.kind)
    }

    pub(crate) fn word(&self, at: usize) -> &str {
        self.tokens
            .get(at)
            .and_then(|token| self.text.get(token.start()..token.end()))
            .unwrap_or("")
    }

    pub(crate) fn line_at(&self, at: usize) -> usize {
        self.tokens
            .get(at)
            .or_else(|| self.tokens.last())
            .map_or(0, super::Token::line)
    }

    pub(crate) fn fail<T>(&self, c: &Cur, message: &str) -> Result<T, Error> {
        let at = if c.pos < c.end { c.pos } else { c.end };
        Err(Error::at(self.line_at(at), message))
    }

    pub(crate) fn tree_after(&self, at: usize) -> usize {
        match self.tokens.get(at) {
            Some(token) if matches!(token.kind, Kind::Open(_)) => token.pair() + 1,
            _ => at + 1,
        }
    }

    pub(crate) fn nth(&self, c: &Cur, n: usize) -> usize {
        let mut at = c.pos;
        for _ in 0..n {
            if at >= c.end {
                return c.end;
            }
            at = self.tree_after(at);
        }
        at
    }

    pub(crate) fn op_at(&self, c: &Cur, at: usize, op: &str) -> bool {
        let bytes = op.as_bytes();
        bytes.iter().enumerate().all(|(index, &byte)| {
            let joint_needed = index + 1 < bytes.len();
            matches!(self.kind(c, at + index), Some(Kind::Punct(found)) if found == byte)
                && (!joint_needed || self.tokens.get(at + index).is_some_and(|token| token.joint))
        })
    }

    pub(crate) fn op(&self, c: &Cur, op: &str) -> bool {
        self.op_at(c, c.pos, op)
    }

    pub(crate) fn op_n(&self, c: &Cur, n: usize, op: &str) -> bool {
        let at = self.nth(c, n);
        self.op_at(c, at, op)
    }

    pub(crate) fn eat_op(&self, c: &mut Cur, op: &str) -> bool {
        if self.op(c, op) {
            c.pos += op.len();
            true
        } else {
            false
        }
    }

    pub(crate) fn expect_op(&self, c: &mut Cur, op: &str) -> Result<(), Error> {
        if self.eat_op(c, op) {
            Ok(())
        } else {
            self.fail(c, &format!("expected `{op}`"))
        }
    }

    pub(crate) fn kw_at(&self, c: &Cur, at: usize, keyword: &str) -> bool {
        self.kind(c, at) == Some(Kind::Ident) && self.word(at) == keyword
    }

    pub(crate) fn kw(&self, c: &Cur, keyword: &str) -> bool {
        self.kw_at(c, c.pos, keyword)
    }

    pub(crate) fn kw_n(&self, c: &Cur, n: usize, keyword: &str) -> bool {
        self.kw_at(c, self.nth(c, n), keyword)
    }

    pub(crate) fn eat_kw(&self, c: &mut Cur, keyword: &str) -> bool {
        if self.kw(c, keyword) {
            c.pos += 1;
            true
        } else {
            false
        }
    }

    pub(crate) fn expect_kw(&self, c: &mut Cur, keyword: &str) -> Result<(), Error> {
        if self.eat_kw(c, keyword) {
            Ok(())
        } else {
            self.fail(c, &format!("expected `{keyword}`"))
        }
    }

    pub(crate) fn ident_at(&self, c: &Cur, at: usize) -> bool {
        self.kind(c, at) == Some(Kind::Ident) && !KEYWORDS.contains(&self.word(at))
    }

    pub(crate) fn ident(&self, c: &Cur) -> bool {
        self.ident_at(c, c.pos)
    }

    pub(crate) fn ident_n(&self, c: &Cur, n: usize) -> bool {
        self.ident_at(c, self.nth(c, n))
    }

    pub(crate) fn any_ident_at(&self, c: &Cur, at: usize) -> bool {
        self.kind(c, at) == Some(Kind::Ident)
    }

    pub(crate) fn expect_ident(&self, c: &mut Cur) -> Result<usize, Error> {
        if self.ident(c) {
            c.pos += 1;
            Ok(c.pos - 1)
        } else {
            self.fail(c, "expected an identifier")
        }
    }

    pub(crate) fn expect_any_ident(&self, c: &mut Cur) -> Result<usize, Error> {
        if self.any_ident_at(c, c.pos) {
            c.pos += 1;
            Ok(c.pos - 1)
        } else {
            self.fail(c, "expected an identifier")
        }
    }

    pub(crate) fn lifetime_at(&self, c: &Cur, at: usize) -> bool {
        self.kind(c, at) == Some(Kind::Lifetime)
    }

    pub(crate) fn group_at(&self, c: &Cur, at: usize, delim: Delim) -> bool {
        self.kind(c, at) == Some(Kind::Open(delim))
    }

    pub(crate) fn group(&self, c: &Cur, delim: Delim) -> bool {
        self.group_at(c, c.pos, delim)
    }

    pub(crate) fn group_n(&self, c: &Cur, n: usize, delim: Delim) -> bool {
        self.group_at(c, self.nth(c, n), delim)
    }

    pub(crate) fn any_group(&self, c: &Cur) -> bool {
        matches!(self.kind(c, c.pos), Some(Kind::Open(_)))
    }

    pub(crate) fn close_of(&self, open: usize) -> usize {
        self.tokens.get(open).map_or(open, super::Token::pair)
    }

    pub(crate) fn expect_group(&self, c: &mut Cur, delim: Delim) -> Result<usize, Error> {
        if self.group(c, delim) {
            let open = c.pos;
            c.pos = self.close_of(open) + 1;
            Ok(open)
        } else {
            let name = match delim {
                Delim::Paren => "parentheses",
                Delim::Bracket => "brackets",
                Delim::Brace => "braces",
            };
            self.fail(c, &format!("expected {name}"))
        }
    }

    pub(crate) fn literal_at(&self, c: &Cur, at: usize) -> Option<LitKind> {
        match self.kind(c, at) {
            Some(Kind::Literal(kind)) => Some(kind),
            _ => None,
        }
    }

    pub(crate) fn lit_len_at(&self, c: &Cur, at: usize) -> Option<usize> {
        match self.kind(c, at) {
            Some(Kind::Literal(_)) => Some(1),
            Some(Kind::Ident) if matches!(self.word(at), "true" | "false") => Some(1),
            Some(Kind::Punct(b'-'))
                if matches!(
                    self.literal_at(c, at + 1),
                    Some(LitKind::Int | LitKind::Float)
                ) =>
            {
                Some(2)
            }
            _ => None,
        }
    }

    pub(crate) fn lit(&self, c: &Cur) -> bool {
        self.lit_len_at(c, c.pos).is_some()
    }

    pub(crate) fn expect_end(&self, c: &Cur) -> Result<(), Error> {
        if c.done() {
            Ok(())
        } else {
            self.fail(c, "unexpected token")
        }
    }

    pub(crate) fn inside(&self, open: usize) -> Cur {
        Cur {
            pos: open + 1,
            end: self.close_of(open),
        }
    }
}
