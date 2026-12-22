use super::{Delim, Error, Kind, LitKind, Token};

const TOKENS_MAX: usize = 4_000_000;
const TEXT_BYTES_MAX: usize = 1 << 31;
const DELIMITER_DEPTH_MAX: usize = 512;
const RAW_HASHES_MAX: usize = 255;
const UNICODE_ESCAPE_DIGITS_MAX: usize = 6;
const PUNCT_CHARS: &[u8] = b"~!@#$%^&*-=+|;:,<.>/?'";
const UNPREFIXED: &[&str] = &[
    "r\"", "r#\"", "r##", "b\"", "b'", "br\"", "br#", "c\"", "cr\"", "cr#",
];

struct Lexer<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    tokens: Vec<Token>,
    open: Vec<usize>,
}

pub(crate) fn lex(text: &str) -> Result<Vec<Token>, Error> {
    if text.len() > TEXT_BYTES_MAX {
        return Err(Error::at(1, &format!("more than {TEXT_BYTES_MAX} bytes")));
    }
    let mut lexer = Lexer {
        text,
        bytes: text.as_bytes(),
        pos: 0,
        line: 1,
        tokens: Vec::new(),
        open: Vec::new(),
    };
    lexer.skip_shebang();
    // Bound: each pass consumes at least one byte of the text or returns.
    loop {
        lexer.skip_whitespace()?;
        if lexer.pos >= lexer.bytes.len() {
            break;
        }
        if lexer.tokens.len() == TOKENS_MAX {
            return Err(lexer.error(&format!("more than {TOKENS_MAX} tokens")));
        }
        lexer.token()?;
    }
    if let Some(&open) = lexer.open.last() {
        let line = lexer.tokens.get(open).map_or(lexer.line, Token::line);
        return Err(Error::at(line, "unclosed delimiter"));
    }
    Ok(lexer.tokens)
}

impl Lexer<'_> {
    fn error(&self, message: &str) -> Error {
        Error::at(self.line, message)
    }

    fn rest(&self) -> &str {
        self.text.get(self.pos..).unwrap_or("")
    }

    fn at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn skip_shebang(&mut self) {
        if self.rest().starts_with('\u{feff}') {
            self.pos += '\u{feff}'.len_utf8();
        }
        let rest = self.rest();
        if let Some(after) = rest.strip_prefix("#!")
            && !after_trivia(after).starts_with('[')
        {
            self.pos += rest.find('\n').unwrap_or(rest.len());
        }
    }

    fn advance_to(&mut self, end: usize) {
        let skipped = self.bytes.get(self.pos..end).unwrap_or_default();
        self.line += skipped.split(|&byte| byte == b'\n').count() - 1;
        self.pos = end;
    }

    fn skip_whitespace(&mut self) -> Result<(), Error> {
        // Bound: each pass consumes a comment or a whitespace character, or returns.
        while let Some(byte) = self.at(0) {
            let rest = self.rest();
            if byte == b'/' {
                if rest.starts_with("//")
                    && (!rest.starts_with("///") || rest.starts_with("////"))
                    && !rest.starts_with("//!")
                {
                    let end = self.pos + line_end(rest);
                    self.advance_to(end);
                    continue;
                }
                if rest.starts_with("/**/") {
                    self.advance_to(self.pos + 4);
                    continue;
                }
                if rest.starts_with("/*")
                    && (!rest.starts_with("/**") || rest.starts_with("/***"))
                    && !rest.starts_with("/*!")
                {
                    let length = block_comment(rest.as_bytes())
                        .ok_or_else(|| self.error("unterminated block comment"))?;
                    self.advance_to(self.pos + length);
                    continue;
                }
            }
            match rest.chars().next() {
                Some(character) if is_whitespace(character) => {
                    self.advance_to(self.pos + character.len_utf8());
                }
                _ => return Ok(()),
            }
        }
        Ok(())
    }

    fn push(&mut self, kind: Kind, end: usize, joint: bool) {
        let start = self.pos;
        let line = self.line;
        self.advance_to(end);
        let index = self.tokens.len();
        self.tokens
            .push(Token::new(kind, joint, start..end, line..self.line, index));
    }

    fn token(&mut self) -> Result<(), Error> {
        let rest = self.rest();
        if let Some((length, inner)) = doc_comment(rest) {
            if has_bare_cr(rest.get(..length).unwrap_or("")) {
                return Err(self.error("a bare carriage return in a doc comment"));
            }
            self.push(Kind::Doc { inner }, self.pos + length, false);
            return Ok(());
        }
        let delimiter = match self.at(0) {
            Some(b'(') => Some((Delim::Paren, true)),
            Some(b'[') => Some((Delim::Bracket, true)),
            Some(b'{') => Some((Delim::Brace, true)),
            Some(b')') => Some((Delim::Paren, false)),
            Some(b']') => Some((Delim::Bracket, false)),
            Some(b'}') => Some((Delim::Brace, false)),
            _ => None,
        };
        match delimiter {
            Some((delim, true)) => self.open_group(delim),
            Some((delim, false)) => self.close_group(delim),
            None => self.leaf(),
        }
    }

    fn open_group(&mut self, delim: Delim) -> Result<(), Error> {
        if self.open.len() == DELIMITER_DEPTH_MAX {
            return Err(self.error(&format!(
                "delimiters nest deeper than {DELIMITER_DEPTH_MAX}"
            )));
        }
        self.open.push(self.tokens.len());
        self.push(Kind::Open(delim), self.pos + 1, false);
        Ok(())
    }

    fn close_group(&mut self, delim: Delim) -> Result<(), Error> {
        let open = self
            .open
            .pop()
            .ok_or_else(|| self.error("unexpected closing delimiter"))?;
        if !matches!(self.tokens.get(open), Some(token) if token.kind == Kind::Open(delim)) {
            return Err(self.error("mismatched closing delimiter"));
        }
        let close = self.tokens.len();
        self.push(Kind::Close(delim), self.pos + 1, false);
        if let Some(token) = self.tokens.get_mut(open) {
            token.set_pair(close);
        }
        if let Some(token) = self.tokens.get_mut(close) {
            token.set_pair(open);
        }
        Ok(())
    }

    fn leaf(&mut self) -> Result<(), Error> {
        let rest = self.rest();
        if let Some((length, kind)) = literal(rest).map_err(|message| self.error(message))? {
            self.push(Kind::Literal(kind), self.pos + length, false);
            return Ok(());
        }
        if let Some(length) = lifetime(rest).map_err(|message| self.error(message))? {
            self.push(Kind::Lifetime, self.pos + length, false);
            return Ok(());
        }
        if let Some(&byte) = rest.as_bytes().first()
            && PUNCT_CHARS.contains(&byte)
            && !rest.starts_with("//")
            && !rest.starts_with("/*")
        {
            if byte == b'\'' {
                return Err(self.error("a quote that starts no literal or lifetime"));
            }
            let after = rest.get(1..).unwrap_or("");
            let joint = after.as_bytes().first().is_some_and(|next| {
                PUNCT_CHARS.contains(next) && !after.starts_with("//") && !after.starts_with("/*")
            });
            self.push(Kind::Punct(byte), self.pos + 1, joint);
            return Ok(());
        }
        if UNPREFIXED.iter().any(|prefix| rest.starts_with(prefix)) {
            return Err(self.error("a malformed literal"));
        }
        let length = ident_any(rest)
            .map_err(|message| self.error(message))?
            .ok_or_else(|| self.error("an unexpected character"))?;
        self.push(Kind::Ident, self.pos + length, false);
        Ok(())
    }
}

fn line_end(rest: &str) -> usize {
    let bytes = rest.as_bytes();
    let mut index = 0;
    // Bound: `index` walks `bytes` once.
    while let Some(&byte) = bytes.get(index) {
        if byte == b'\n' || byte == b'\r' && bytes.get(index + 1) == Some(&b'\n') {
            return index;
        }
        index += 1;
    }
    bytes.len()
}

fn after_trivia(mut rest: &str) -> &str {
    // Bound: each pass drops a comment or a whitespace character, or returns.
    loop {
        let plain_line = rest.starts_with("//")
            && (!rest.starts_with("///") || rest.starts_with("////"))
            && !rest.starts_with("//!");
        let plain_block = rest.starts_with("/**/")
            || rest.starts_with("/*")
                && (!rest.starts_with("/**") || rest.starts_with("/***"))
                && !rest.starts_with("/*!");
        let skip = if plain_line {
            Some(line_end(rest))
        } else if plain_block {
            block_comment(rest.as_bytes())
        } else {
            rest.chars()
                .next()
                .filter(|&character| is_whitespace(character))
                .map(char::len_utf8)
        };
        match skip.and_then(|length| rest.get(length..)) {
            Some(after) => rest = after,
            None => return rest,
        }
    }
}

fn block_comment(bytes: &[u8]) -> Option<usize> {
    let mut depth = 0usize;
    let mut index = 0;
    // Bound: `index` walks `bytes` once.
    while index + 1 < bytes.len() {
        let pair = (bytes.get(index), bytes.get(index + 1));
        if pair == (Some(&b'/'), Some(&b'*')) {
            depth += 1;
            index += 1;
        } else if pair == (Some(&b'*'), Some(&b'/')) {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(index + 2);
            }
            index += 1;
        }
        index += 1;
    }
    None
}

fn doc_comment(rest: &str) -> Option<(usize, bool)> {
    if rest.starts_with("//!") {
        return Some((line_end(rest), true));
    }
    if rest.starts_with("/*!") {
        return block_comment(rest.as_bytes()).map(|length| (length, true));
    }
    if rest.starts_with("///") && !rest.starts_with("////") {
        return Some((line_end(rest), false));
    }
    if rest.starts_with("/**") && !rest.starts_with("/***") {
        return block_comment(rest.as_bytes()).map(|length| (length, false));
    }
    None
}

fn has_bare_cr(text: &str) -> bool {
    text.match_indices('\r').any(|(index, _)| {
        !text
            .get(index + 1..)
            .is_some_and(|after| after.starts_with('\n'))
    })
}

pub(crate) fn is_whitespace(character: char) -> bool {
    character.is_whitespace() || character == '\u{200e}' || character == '\u{200f}'
}

fn is_ident_start(byte: u8) -> bool {
    byte == b'_' || byte.is_ascii_alphabetic()
}

fn is_ident_continue(byte: u8) -> bool {
    byte == b'_' || byte.is_ascii_alphanumeric()
}

fn ident_not_raw(rest: &str) -> Result<Option<usize>, &'static str> {
    let bytes = rest.as_bytes();
    match bytes.first() {
        Some(&byte) if is_ident_start(byte) => {}
        Some(&byte) if !byte.is_ascii() && !rest.starts_with(is_whitespace) => {
            return Err("a non-ASCII identifier, which this reader refuses");
        }
        _ => return Ok(None),
    }
    let length = bytes
        .iter()
        .position(|&byte| !is_ident_continue(byte))
        .unwrap_or(bytes.len());
    let after = rest.get(length..).unwrap_or("");
    if after
        .as_bytes()
        .first()
        .is_some_and(|byte| !byte.is_ascii())
        && !after.starts_with(is_whitespace)
    {
        return Err("a non-ASCII identifier, which this reader refuses");
    }
    Ok(Some(length))
}

fn ident_any(rest: &str) -> Result<Option<usize>, &'static str> {
    let Some(raw) = rest.strip_prefix("r#") else {
        return ident_not_raw(rest);
    };
    let Some(length) = ident_not_raw(raw)? else {
        return Ok(None);
    };
    if matches!(
        raw.get(..length),
        Some("_" | "super" | "self" | "Self" | "crate")
    ) {
        return Err("a raw identifier that cannot be raw");
    }
    Ok(Some(length + 2))
}

fn lifetime(rest: &str) -> Result<Option<usize>, &'static str> {
    let Some(after) = rest.strip_prefix('\'') else {
        return Ok(None);
    };
    let length = ident_any(after)?;
    let Some(length) = length else {
        return Ok(None);
    };
    let next = after.get(length..).unwrap_or("");
    if next.starts_with('\'') || next.starts_with('#') && !after.starts_with("r#") {
        return Ok(None);
    }
    Ok(Some(length + 1))
}

fn suffix(rest: &str, length: usize) -> Result<usize, &'static str> {
    let after = rest.get(length..).unwrap_or("");
    let extra = ident_not_raw(after)?.unwrap_or(0);
    Ok(length + extra)
}

fn literal(rest: &str) -> Result<Option<(usize, LitKind)>, &'static str> {
    let bytes = rest.as_bytes();
    let found = match bytes.first() {
        Some(b'"') => cooked(rest, 1, Text::Str).map(|end| (end, LitKind::Str)),
        Some(b'r') if matches!(bytes.get(1), Some(b'"' | b'#')) => {
            raw(rest, 1, Text::Str).map(|end| (end, LitKind::Str))
        }
        Some(b'b') => match bytes.get(1) {
            Some(b'"') => cooked(rest, 2, Text::Bytes).map(|end| (end, LitKind::ByteStr)),
            Some(b'r') if matches!(bytes.get(2), Some(b'"' | b'#')) => {
                raw(rest, 2, Text::Bytes).map(|end| (end, LitKind::ByteStr))
            }
            Some(b'\'') => quoted(rest, 2, Text::Bytes).map(|end| (end, LitKind::Byte)),
            _ => None,
        },
        Some(b'c') => match bytes.get(1) {
            Some(b'"') => cooked(rest, 2, Text::CStr).map(|end| (end, LitKind::CStr)),
            Some(b'r') if matches!(bytes.get(2), Some(b'"' | b'#')) => {
                raw(rest, 2, Text::CStr).map(|end| (end, LitKind::CStr))
            }
            _ => None,
        },
        Some(b'\'') => quoted(rest, 1, Text::Str).map(|end| (end, LitKind::Char)),
        Some(byte) if byte.is_ascii_digit() => {
            return number(rest).map(Some);
        }
        _ => None,
    };
    match found {
        Some((end, kind)) => Ok(Some((suffix(rest, end)?, kind))),
        None => Ok(None),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Text {
    Str,
    Bytes,
    CStr,
}

fn cooked(rest: &str, open: usize, text: Text) -> Option<usize> {
    let mut chars = rest.get(open..)?.char_indices().peekable();
    // Bound: each pass takes at least one character of a finite literal.
    while let Some((index, character)) = chars.next() {
        match character {
            '"' => return Some(open + index + 1),
            '\r' => {
                chars.next_if(|&(_, next)| next == '\n')?;
            }
            '\0' if text == Text::CStr => return None,
            '\\' => {
                let body = rest.get(open + index..)?;
                let length = escape(body, text, true)?;
                // Bound: an escape is shorter than the literal that holds it.
                while chars.next_if(|&(next, _)| next < index + length).is_some() {}
            }
            other if text == Text::Bytes && !other.is_ascii() => return None,
            _ => {}
        }
    }
    None
}

fn escape(body: &str, text: Text, in_string: bool) -> Option<usize> {
    let bytes = body.as_bytes();
    let hex = |index: usize| bytes.get(index).is_some_and(u8::is_ascii_hexdigit);
    match bytes.get(1)? {
        b'x' => {
            let first_ok = match text {
                Text::Str => bytes
                    .get(2)
                    .is_some_and(|byte| (b'0'..=b'7').contains(byte)),
                Text::Bytes | Text::CStr => hex(2),
            };
            let nonzero = text != Text::CStr || body.get(2..4) != Some("00");
            (first_ok && hex(3) && nonzero).then_some(4)
        }
        b'n' | b'r' | b't' | b'\\' | b'\'' | b'"' => Some(2),
        b'0' => (text != Text::CStr).then_some(2),
        b'u' if text != Text::Bytes => unicode_escape(body, text),
        b'\n' | b'\r' if in_string => continuation(body),
        _ => None,
    }
}

fn unicode_escape(body: &str, text: Text) -> Option<usize> {
    let bytes = body.as_bytes();
    if bytes.get(2) != Some(&b'{') {
        return None;
    }
    let mut value = 0u32;
    let mut digits = 0;
    let mut index = 3;
    // Bound: at most UNICODE_ESCAPE_DIGITS_MAX digits and their underscores.
    while let Some(&byte) = bytes.get(index) {
        index += 1;
        let digit = match byte {
            b'0'..=b'9' => byte - b'0',
            b'a'..=b'f' => byte - b'a' + 10,
            b'A'..=b'F' => byte - b'A' + 10,
            b'_' if digits > 0 => continue,
            b'}' if digits > 0 => {
                let character = char::from_u32(value)?;
                return (text != Text::CStr || character != '\0').then_some(index);
            }
            _ => return None,
        };
        if digits == UNICODE_ESCAPE_DIGITS_MAX {
            return None;
        }
        value = value * 16 + u32::from(digit);
        digits += 1;
    }
    None
}

fn continuation(body: &str) -> Option<usize> {
    let bytes = body.as_bytes();
    let mut index = 1;
    let mut last = *bytes.get(index)?;
    index += 1;
    // Bound: `index` walks the whitespace after the backslash once.
    loop {
        if last == b'\r' {
            if bytes.get(index) != Some(&b'\n') {
                return None;
            }
            index += 1;
            last = b'\n';
            continue;
        }
        match bytes.get(index) {
            Some(&byte @ (b' ' | b'\t' | b'\n' | b'\r')) => {
                last = byte;
                index += 1;
            }
            Some(_) => return Some(index),
            None => return None,
        }
    }
}

fn raw(rest: &str, prefix: usize, text: Text) -> Option<usize> {
    let after = rest.get(prefix..)?;
    let hashes = after.bytes().take_while(|&byte| byte == b'#').count();
    if hashes > RAW_HASHES_MAX || after.as_bytes().get(hashes) != Some(&b'"') {
        return None;
    }
    let body_start = prefix + hashes + 1;
    let bytes = rest.as_bytes();
    let mut index = body_start;
    // Bound: `index` walks the literal once.
    while let Some(&byte) = bytes.get(index) {
        match byte {
            b'"' if bytes
                .get(index + 1..index + 1 + hashes)
                .is_some_and(|run| run.iter().all(|&hash| hash == b'#')) =>
            {
                return Some(index + 1 + hashes);
            }
            b'\r' if bytes.get(index + 1) != Some(&b'\n') => return None,
            0 if text == Text::CStr => return None,
            other if text == Text::Bytes && !other.is_ascii() => return None,
            _ => {}
        }
        index += 1;
    }
    None
}

fn quoted(rest: &str, open: usize, text: Text) -> Option<usize> {
    let body = rest.get(open..)?;
    let length = if body.starts_with('\\') {
        escape(body, text, false)?
    } else {
        let character = body.chars().next()?;
        if text == Text::Bytes && !character.is_ascii() {
            return None;
        }
        character.len_utf8()
    };
    (body.as_bytes().get(length) == Some(&b'\'')).then_some(open + length + 1)
}

fn number(rest: &str) -> Result<(usize, LitKind), &'static str> {
    if let Some(length) = float_digits(rest) {
        return Ok((suffix(rest, length)?, LitKind::Float));
    }
    let length = int_digits(rest).ok_or("a malformed integer")?;
    Ok((suffix(rest, length)?, LitKind::Int))
}

fn float_digits(rest: &str) -> Option<usize> {
    let bytes = rest.as_bytes();
    let mut length = 1;
    let mut has_dot = false;
    let mut has_exp = false;
    // Bound: `length` walks `bytes` once.
    while let Some(&byte) = bytes.get(length) {
        match byte {
            b'0'..=b'9' | b'_' => length += 1,
            b'.' if !has_dot => {
                let next = bytes.get(length + 1).copied();
                if next.is_some_and(|next| next == b'.' || is_ident_start(next) || !next.is_ascii())
                {
                    return None;
                }
                length += 1;
                has_dot = true;
            }
            b'e' | b'E' => {
                length += 1;
                has_exp = true;
                break;
            }
            _ => break,
        }
    }
    if !has_exp {
        return has_dot.then_some(length);
    }
    exponent(bytes, length, has_dot)
}

fn exponent(bytes: &[u8], mut length: usize, has_dot: bool) -> Option<usize> {
    let before = has_dot.then_some(length - 1);
    let mut has_sign = false;
    let mut has_value = false;
    // Bound: `length` walks `bytes` once.
    while let Some(&byte) = bytes.get(length) {
        match byte {
            b'+' | b'-' if has_value => break,
            b'+' | b'-' if has_sign => return before,
            b'+' | b'-' => has_sign = true,
            b'0'..=b'9' => has_value = true,
            b'_' => {}
            _ => break,
        }
        length += 1;
    }
    if has_value { Some(length) } else { before }
}

fn int_digits(rest: &str) -> Option<usize> {
    let (base, prefix) = match rest.get(..2) {
        Some("0x") => (16, 2),
        Some("0o") => (8, 2),
        Some("0b") => (2, 2),
        _ => (10, 0),
    };
    let bytes = rest.as_bytes();
    let mut length = prefix;
    let mut empty = true;
    // Bound: `length` walks `bytes` once.
    while let Some(&byte) = bytes.get(length) {
        let digit = match byte {
            b'0'..=b'9' => u32::from(byte - b'0'),
            b'a'..=b'f' => u32::from(byte - b'a') + 10,
            b'A'..=b'F' => u32::from(byte - b'A') + 10,
            b'_' if empty && base == 10 => return None,
            b'_' => {
                length += 1;
                continue;
            }
            _ => break,
        };
        if digit >= base {
            if byte.is_ascii_digit() {
                return None;
            }
            break;
        }
        length += 1;
        empty = false;
    }
    (!empty).then_some(length)
}
