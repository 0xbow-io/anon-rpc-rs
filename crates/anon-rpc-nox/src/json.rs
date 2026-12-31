use alloc::string::String;
use alloc::vec::Vec;

pub const TEXT_MAX: usize = 1 << 20;
pub const NODES_MAX: usize = 1 << 14;
pub const DEPTH_MAX: usize = 16;
const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JsonError {
    TooLong,
    TooMany,
    TooDeep,
    Syntax,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Object,
    Array,
    String,
    Number,
    True,
    False,
    Null,
}

#[derive(Clone, Copy, Debug)]
struct Node {
    kind: Kind,
    start: u32,
    end: u32,
    key_start: u32,
    key_end: u32,
    first_child: u32,
    next: u32,
    last_child: u32,
}

pub struct Doc<'a> {
    text: &'a [u8],
    nodes: Vec<Node>,
}

struct Parser<'a> {
    text: &'a [u8],
    at: usize,
    nodes: Vec<Node>,
    stack: Vec<u32>,
    key: Option<(u32, u32)>,
}

fn index(value: usize) -> Result<u32, JsonError> {
    u32::try_from(value).map_err(|_| JsonError::TooLong)
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.text.get(self.at).copied()
    }

    fn skip_space(&mut self) {
        // Bound: `at` rises toward `text.len()`.
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.at += 1;
        }
    }

    fn literal(&mut self, word: &[u8]) -> Result<(), JsonError> {
        let end = self.at + word.len();
        if self.text.get(self.at..end) != Some(word) {
            return Err(JsonError::Syntax);
        }
        self.at = end;
        Ok(())
    }

    fn code_unit(&mut self) -> Result<u32, JsonError> {
        let unit = self
            .text
            .get(self.at + 2..)
            .and_then(hex4)
            .ok_or(JsonError::Syntax)?;
        self.at += 6;
        Ok(unit)
    }

    fn escape(&mut self) -> Result<(), JsonError> {
        match self.text.get(self.at + 1) {
            Some(b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') => {
                self.at += 2;
                Ok(())
            }
            Some(b'u') => match self.code_unit()? {
                0xD800..=0xDBFF => {
                    if self.peek() != Some(b'\\') || self.text.get(self.at + 1) != Some(&b'u') {
                        return Err(JsonError::Syntax);
                    }
                    match self.code_unit()? {
                        0xDC00..=0xDFFF => Ok(()),
                        _ => Err(JsonError::Syntax),
                    }
                }
                0xDC00..=0xDFFF => Err(JsonError::Syntax),
                _ => Ok(()),
            },
            _ => Err(JsonError::Syntax),
        }
    }

    fn string_span(&mut self) -> Result<(u32, u32), JsonError> {
        if self.peek() != Some(b'"') {
            return Err(JsonError::Syntax);
        }
        self.at += 1;
        let start = self.at;
        // Bound: `at` rises toward `text.len()`.
        loop {
            match self.peek() {
                None => return Err(JsonError::Syntax),
                Some(b'"') => break,
                Some(b'\\') => self.escape()?,
                Some(byte) if byte < 0x20 => return Err(JsonError::Syntax),
                Some(_) => self.at += 1,
            }
        }
        let end = self.at;
        self.at += 1;
        Ok((index(start)?, index(end)?))
    }

    fn digits(&mut self) -> usize {
        let start = self.at;
        // Bound: `at` rises toward `text.len()`.
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.at += 1;
        }
        self.at - start
    }

    fn number_span(&mut self) -> Result<(u32, u32), JsonError> {
        let start = self.at;
        if self.peek() == Some(b'-') {
            self.at += 1;
        }
        let leading_zero = self.peek() == Some(b'0');
        let whole = self.digits();
        if whole == 0 || (leading_zero && whole > 1) {
            return Err(JsonError::Syntax);
        }
        if self.peek() == Some(b'.') {
            self.at += 1;
            if self.digits() == 0 {
                return Err(JsonError::Syntax);
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.at += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.at += 1;
            }
            if self.digits() == 0 {
                return Err(JsonError::Syntax);
            }
        }
        Ok((index(start)?, index(self.at)?))
    }

    fn push(&mut self, kind: Kind, start: u32, end: u32) -> Result<u32, JsonError> {
        if self.nodes.len() >= NODES_MAX {
            return Err(JsonError::TooMany);
        }
        let at = index(self.nodes.len())?;
        let (key_start, key_end) = self.key.take().unwrap_or((NONE, NONE));
        self.nodes.push(Node {
            kind,
            start,
            end,
            key_start,
            key_end,
            first_child: NONE,
            next: NONE,
            last_child: NONE,
        });
        if let Some(&parent) = self.stack.last() {
            let previous = self
                .nodes
                .get(parent as usize)
                .map_or(NONE, |node| node.last_child);
            if let Some(node) = self.nodes.get_mut(previous as usize) {
                node.next = at;
            }
            if let Some(node) = self.nodes.get_mut(parent as usize) {
                if node.first_child == NONE {
                    node.first_child = at;
                }
                node.last_child = at;
            }
        }
        Ok(at)
    }

    fn value(&mut self) -> Result<(), JsonError> {
        self.skip_space();
        let start = index(self.at)?;
        match self.peek().ok_or(JsonError::Syntax)? {
            b'{' | b'[' => {
                let kind = if self.peek() == Some(b'{') {
                    Kind::Object
                } else {
                    Kind::Array
                };
                self.at += 1;
                if self.stack.len() >= DEPTH_MAX {
                    return Err(JsonError::TooDeep);
                }
                let node = self.push(kind, start, start)?;
                self.stack.push(node);
                return Ok(());
            }
            b'"' => {
                let (from, to) = self.string_span()?;
                self.push(Kind::String, from, to)?;
            }
            b't' => {
                self.literal(b"true")?;
                self.push(Kind::True, start, start)?;
            }
            b'f' => {
                self.literal(b"false")?;
                self.push(Kind::False, start, start)?;
            }
            b'n' => {
                self.literal(b"null")?;
                self.push(Kind::Null, start, start)?;
            }
            _ => {
                let (from, to) = self.number_span()?;
                self.push(Kind::Number, from, to)?;
            }
        }
        Ok(())
    }

    fn top_kind(&self) -> Option<Kind> {
        let top = *self.stack.last()?;
        self.nodes.get(top as usize).map(|node| node.kind)
    }

    fn member_key(&mut self) -> Result<(), JsonError> {
        self.skip_space();
        let span = self.string_span()?;
        self.skip_space();
        if self.peek() != Some(b':') {
            return Err(JsonError::Syntax);
        }
        self.at += 1;
        self.key = Some(span);
        Ok(())
    }

    fn close(&mut self) -> Result<(), JsonError> {
        let top = self.stack.pop().ok_or(JsonError::Syntax)?;
        let end = index(self.at)?;
        if let Some(node) = self.nodes.get_mut(top as usize) {
            node.end = end;
        }
        Ok(())
    }

    fn after_open(&mut self) -> Result<bool, JsonError> {
        self.skip_space();
        let closing = match self.top_kind() {
            Some(Kind::Object) => b'}',
            Some(Kind::Array) => b']',
            _ => return Ok(false),
        };
        if self.peek() == Some(closing) {
            self.at += 1;
            self.close()?;
            return Ok(true);
        }
        if closing == b'}' {
            self.member_key()?;
        }
        Ok(false)
    }

    fn after_value(&mut self) -> Result<bool, JsonError> {
        // Bound: each turn closes one container on the stack, at most `DEPTH_MAX`.
        loop {
            let Some(kind) = self.top_kind() else {
                return Ok(true);
            };
            self.skip_space();
            let closing = if kind == Kind::Object { b'}' } else { b']' };
            match self.peek() {
                Some(b',') => {
                    self.at += 1;
                    if kind == Kind::Object {
                        self.member_key()?;
                    }
                    return Ok(false);
                }
                Some(byte) if byte == closing => {
                    self.at += 1;
                    self.close()?;
                }
                _ => return Err(JsonError::Syntax),
            }
        }
    }
}

pub fn parse(text: &[u8]) -> Result<Doc<'_>, JsonError> {
    if text.len() > TEXT_MAX {
        return Err(JsonError::TooLong);
    }
    if core::str::from_utf8(text).is_err() {
        return Err(JsonError::Syntax);
    }
    let mut parser = Parser {
        text,
        at: 0,
        nodes: Vec::new(),
        stack: Vec::new(),
        key: None,
    };
    // Bound: each turn adds a node or closes a container; `NODES_MAX` caps both.
    for _ in 0..=2 * NODES_MAX {
        let opened_before = parser.stack.len();
        parser.value()?;
        let done = if parser.stack.len() > opened_before {
            if parser.after_open()? {
                parser.after_value()?
            } else {
                false
            }
        } else {
            parser.after_value()?
        };
        if done {
            parser.skip_space();
            if parser.at != text.len() {
                return Err(JsonError::Syntax);
            }
            return Ok(Doc {
                text,
                nodes: parser.nodes,
            });
        }
    }
    Err(JsonError::TooMany)
}

#[derive(Clone, Copy)]
pub struct Value<'d, 'a> {
    doc: &'d Doc<'a>,
    at: u32,
}

impl<'a> Doc<'a> {
    pub fn root(&self) -> Value<'_, 'a> {
        Value { doc: self, at: 0 }
    }
}

impl<'d, 'a> Value<'d, 'a> {
    fn node(&self) -> Option<&'d Node> {
        self.doc.nodes.get(self.at as usize)
    }

    pub fn kind(&self) -> Option<Kind> {
        self.node().map(|node| node.kind)
    }

    pub fn children(&self) -> Children<'d, 'a> {
        Children {
            doc: self.doc,
            next: self.node().map_or(NONE, |node| node.first_child),
        }
    }

    pub fn key(&self) -> Option<&'a [u8]> {
        let node = self.node()?;
        self.doc
            .text
            .get(node.key_start as usize..node.key_end as usize)
    }

    pub fn get(&self, key: &str) -> Option<Value<'d, 'a>> {
        if self.kind() != Some(Kind::Object) {
            return None;
        }
        self.children()
            .find(|child| child.key() == Some(key.as_bytes()))
    }

    pub fn raw(&self) -> Option<&'a [u8]> {
        let node = self.node()?;
        self.doc.text.get(node.start as usize..node.end as usize)
    }

    pub fn str(&self) -> Option<String> {
        if self.kind() != Some(Kind::String) {
            return None;
        }
        unescape(self.raw()?)
    }

    pub fn u64(&self) -> Option<u64> {
        if self.kind() != Some(Kind::Number) {
            return None;
        }
        let raw = self.raw()?;
        if raw.is_empty() || raw.len() > 20 || !raw.iter().all(u8::is_ascii_digit) {
            return None;
        }
        if raw.len() > 1 && raw.first() == Some(&b'0') {
            return None;
        }
        let mut value: u64 = 0;
        for digit in raw {
            value = value
                .checked_mul(10)?
                .checked_add(u64::from(digit - b'0'))?;
        }
        Some(value)
    }

    pub fn bool(&self) -> Option<bool> {
        match self.kind()? {
            Kind::True => Some(true),
            Kind::False => Some(false),
            _ => None,
        }
    }
}

pub struct Children<'d, 'a> {
    doc: &'d Doc<'a>,
    next: u32,
}

impl<'d, 'a> Iterator for Children<'d, 'a> {
    type Item = Value<'d, 'a>;

    fn next(&mut self) -> Option<Value<'d, 'a>> {
        let node = self.doc.nodes.get(self.next as usize)?;
        let value = Value {
            doc: self.doc,
            at: self.next,
        };
        self.next = node.next;
        Some(value)
    }
}

fn hex4(digits: &[u8]) -> Option<u32> {
    let mut value = 0u32;
    for digit in digits.get(..4)? {
        value = (value << 4) | char::from(*digit).to_digit(16)?;
    }
    Some(value)
}

fn unescape(raw: &[u8]) -> Option<String> {
    let text = core::str::from_utf8(raw).ok()?;
    if !raw.contains(&b'\\') {
        return Some(String::from(text));
    }
    let mut out = String::new();
    let mut at = 0;
    // Bound: `at` rises toward `raw.len()`.
    while let Some(&byte) = raw.get(at) {
        if byte != b'\\' {
            let ch = text.get(at..)?.chars().next()?;
            out.push(ch);
            at += ch.len_utf8();
            continue;
        }
        let escape = *raw.get(at + 1)?;
        at += 2;
        let ch = match escape {
            b'"' => '"',
            b'\\' => '\\',
            b'/' => '/',
            b'b' => '\u{8}',
            b'f' => '\u{c}',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                let (ch, used) = unicode_escape(raw.get(at..)?)?;
                at += used;
                ch
            }
            _ => return None,
        };
        out.push(ch);
    }
    Some(out)
}

fn unicode_escape(rest: &[u8]) -> Option<(char, usize)> {
    let high = hex4(rest)?;
    if (0xD800..0xDC00).contains(&high) {
        if rest.get(4..6) != Some(b"\\u") {
            return None;
        }
        let low = hex4(rest.get(6..)?)?;
        if !(0xDC00..0xE000).contains(&low) {
            return None;
        }
        let code = 0x10000 + ((high - 0xD800) << 10) + (low - 0xDC00);
        return Some((char::from_u32(code)?, 10));
    }
    Some((char::from_u32(high)?, 4))
}
