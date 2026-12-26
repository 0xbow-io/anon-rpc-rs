use super::{Attr, Cur, Delim, Error, Kind, Meta, Parser, Unit};

const ATTRIBUTES_MAX: usize = 4096;
const PATH_SEGMENTS_MAX: usize = 256;

impl Parser<'_> {
    pub(crate) fn pound_at(&self, c: &Cur, at: usize) -> bool {
        matches!(self.kind(c, at), Some(Kind::Punct(b'#') | Kind::Doc { .. }))
    }

    pub(crate) fn inner_attr_next(&self, c: &Cur) -> bool {
        match self.kind(c, c.pos) {
            Some(Kind::Doc { inner }) => inner,
            Some(Kind::Punct(b'#')) => self.op_at(c, c.pos + 1, "!"),
            _ => false,
        }
    }

    pub(crate) fn inner_attrs(&mut self, c: &mut Cur) -> Result<Vec<usize>, Error> {
        let mut found = Vec::new();
        // Bound: at most ATTRIBUTES_MAX attributes, each consuming tokens.
        while self.inner_attr_next(c) {
            if found.len() == ATTRIBUTES_MAX {
                return self.fail(c, "too many attributes");
            }
            found.push(self.attribute(c, true)?);
        }
        Ok(found)
    }

    pub(crate) fn outer_attrs(&mut self, c: &mut Cur) -> Result<Vec<usize>, Error> {
        let mut found = Vec::new();
        // Bound: at most ATTRIBUTES_MAX attributes, each consuming tokens.
        while self.pound_at(c, c.pos) {
            if found.len() == ATTRIBUTES_MAX {
                return self.fail(c, "too many attributes");
            }
            found.push(self.attribute(c, false)?);
        }
        Ok(found)
    }

    fn attribute(&mut self, c: &mut Cur, inner: bool) -> Result<usize, Error> {
        let first = c.pos;
        if let Some(Kind::Doc { inner: doc_inner }) = self.kind(c, first) {
            if doc_inner != inner {
                return self.fail(c, "expected an outer attribute");
            }
            c.pos += 1;
            self.attrs.push(Attr {
                first,
                path: Vec::new(),
                meta: Meta::Doc,
            });
            return Ok(self.attrs.len() - 1);
        }
        self.expect_op(c, "#")?;
        if inner {
            self.expect_op(c, "!")?;
        }
        let open = self.expect_group(c, Delim::Bracket)?;
        let mut body = self.inside(open);
        let path = self.meta_path(&mut body)?;
        let meta = self.meta_rest(&mut body)?;
        self.attrs.push(Attr { first, path, meta });
        Ok(self.attrs.len() - 1)
    }

    pub(crate) fn meta_path(&self, c: &mut Cur) -> Result<Vec<usize>, Error> {
        if self.kw(c, "unsafe") {
            c.pos += 1;
            return Ok(vec![c.pos - 1]);
        }
        self.mod_style_path(c)
    }

    pub(crate) fn mod_style_path(&self, c: &mut Cur) -> Result<Vec<usize>, Error> {
        self.eat_op(c, "::");
        let mut segments = Vec::new();
        // Bound: at most PATH_SEGMENTS_MAX segments, each consuming tokens.
        loop {
            let segment_ok = self.ident(c)
                || ["super", "self", "Self", "crate"]
                    .iter()
                    .any(|keyword| self.kw(c, keyword));
            if !segment_ok {
                break;
            }
            if segments.len() == PATH_SEGMENTS_MAX {
                return self.fail(c, "a path with too many segments");
            }
            segments.push(c.pos);
            c.pos += 1;
            if !self.op(c, "::") {
                return Ok(segments);
            }
            c.pos += 2;
        }
        if segments.is_empty() {
            self.fail(c, "expected an identifier")
        } else {
            self.fail(c, "expected path segment after `::`")
        }
    }

    fn meta_rest(&mut self, c: &mut Cur) -> Result<Meta, Error> {
        if self.any_group(c) {
            let open = c.pos;
            c.pos = self.close_of(open) + 1;
            self.expect_end(c)?;
            return Ok(Meta::List { open });
        }
        if self.op(c, "=") && !self.op(c, "==") && !self.op(c, "=>") {
            c.pos += 1;
            let start = c.pos;
            if let Some(length) = self.lit_len_at(c, c.pos)
                && c.pos + length == c.end
            {
                c.pos = c.end;
                return Ok(Meta::NameValue {
                    value: start..c.end,
                });
            }
            if self.pound_at(c, c.pos) && self.group_n(c, 1, Delim::Bracket) {
                return self.fail(c, "unexpected attribute inside of attribute");
            }
            self.queue_range(Unit::Expr, start..c.end);
            c.pos = c.end;
            return Ok(Meta::NameValue {
                value: start..c.end,
            });
        }
        self.expect_end(c)?;
        Ok(Meta::Path)
    }
}
