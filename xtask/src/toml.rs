use std::collections::{BTreeMap, BTreeSet};

pub type Table = BTreeMap<String, Value>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    String(String),
    Integer(i64),
    Boolean(bool),
    Date(String),
    Array(Vec<Value>),
    Table(Table),
}

impl Value {
    pub fn get(&self, key: &str) -> Option<&Value> {
        self.as_table()?.get(key)
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(text) => Some(text),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Boolean(value) => Some(*value),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&Vec<Value>> {
        match self {
            Self::Array(items) => Some(items),
            _ => None,
        }
    }

    pub fn as_table(&self) -> Option<&Table> {
        match self {
            Self::Table(table) => Some(table),
            _ => None,
        }
    }
}

const NESTING_MAX: usize = 32;
const KEY_SEGMENTS_MAX: usize = 32;

pub fn parse(text: &str) -> Result<Table, String> {
    let mut reader = Reader {
        bytes: text.as_bytes(),
        text,
        at: 0,
    };
    let mut document = Document::default();
    // Bound: each pass reads a statement, so the text bounds the loop.
    loop {
        let before = reader.at;
        let line = |reader: &Reader<'_>| reader.line_of(before);
        reader
            .skip_space_and_lines()
            .map_err(|error| format!("line {}: {error}", line(&reader)))?;
        if reader.at == reader.bytes.len() {
            return Ok(document.root);
        }
        let start = reader.at;
        document
            .statement(&mut reader)
            .map_err(|error| format!("line {}: {error}", reader.line_of(start)))?;
        assert!(reader.at > start, "a statement reads text");
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Header,
    Implicit,
    Dotted,
    Inline,
    TableArray,
}

#[derive(Default)]
struct Document {
    root: Table,
    current: Vec<String>,
    kinds: BTreeMap<Vec<String>, Kind>,
}

impl Document {
    fn statement(&mut self, reader: &mut Reader<'_>) -> Result<(), String> {
        if reader.eat("[[") {
            let path = reader.key_path(b"]")?;
            reader.expect("]]")?;
            self.append_table(path)?;
        } else if reader.eat("[") {
            let path = reader.key_path(b"]")?;
            reader.expect("]")?;
            self.define_table(path)?;
        } else {
            let path = reader.key_path(b"=")?;
            reader.expect("=")?;
            reader.skip_spaces();
            let value = reader.value()?;
            let mut full = self.current.clone();
            full.extend(path);
            self.insert(&full, self.current.len(), value)?;
        }
        reader.end_of_line()
    }

    fn frozen(&self, path: &[String]) -> bool {
        prefixes(path, 1).any(|prefix| self.kinds.get(prefix) == Some(&Kind::Inline))
    }

    fn mark_parents(&mut self, path: &[String]) {
        for prefix in prefixes(path, 1).take(path.len().saturating_sub(1)) {
            self.kinds.entry(prefix.to_vec()).or_insert(Kind::Implicit);
        }
    }

    fn define_table(&mut self, path: Vec<String>) -> Result<(), String> {
        let defined = !matches!(self.kinds.get(&path), None | Some(Kind::Implicit));
        if defined || self.frozen(&path) {
            return Err(format!("table {} is defined twice", path.join(".")));
        }
        self.table_at(&path)?;
        self.mark_parents(&path);
        self.kinds.insert(path.clone(), Kind::Header);
        self.current = path;
        Ok(())
    }

    fn append_table(&mut self, path: Vec<String>) -> Result<(), String> {
        let (last, parents) = path.split_last().ok_or("an empty table name")?;
        let kind = self.kinds.get(&path).copied();
        if self.frozen(&path) || !matches!(kind, None | Some(Kind::TableArray)) {
            return Err(format!("{} is not an array of tables", path.join(".")));
        }
        let parent = self.table_at(parents)?;
        if kind.is_none() && parent.contains_key(last) {
            return Err(format!("{} is not an array of tables", path.join(".")));
        }
        let entry = parent
            .entry(last.clone())
            .or_insert_with(|| Value::Array(Vec::new()));
        let Value::Array(items) = entry else {
            return Err(format!("{} is not an array of tables", path.join(".")));
        };
        items.push(Value::Table(Table::new()));
        self.mark_parents(&path);
        self.kinds
            .retain(|known, _| known.len() <= path.len() || !known.starts_with(&path));
        self.kinds.insert(path.clone(), Kind::TableArray);
        self.current = path;
        Ok(())
    }

    fn table_at(&mut self, path: &[String]) -> Result<&mut Table, String> {
        let mut table = &mut self.root;
        for (segment, prefix) in path.iter().zip(prefixes(path, 1)) {
            let entry = table
                .entry(segment.clone())
                .or_insert_with(|| Value::Table(Table::new()));
            table = match entry {
                Value::Table(child) => child,
                Value::Array(items) if self.kinds.get(prefix) == Some(&Kind::TableArray) => {
                    match items.last_mut() {
                        Some(Value::Table(child)) => child,
                        _ => return Err(format!("{} holds no table", prefix.join("."))),
                    }
                }
                _ => return Err(format!("{} is not a table", prefix.join("."))),
            };
        }
        Ok(table)
    }

    fn insert(&mut self, path: &[String], dotted_from: usize, value: Value) -> Result<(), String> {
        let (last, parents) = path.split_last().ok_or("an empty key")?;
        for prefix in prefixes(parents, dotted_from + 1) {
            if !matches!(self.kinds.get(prefix), None | Some(Kind::Dotted)) {
                return Err(format!("{} is defined twice", prefix.join(".")));
            }
        }
        let is_table = matches!(value, Value::Table(_));
        let table = self.table_at(parents)?;
        if table.contains_key(last) {
            return Err(format!("{} is defined twice", path.join(".")));
        }
        table.insert(last.clone(), value);
        for prefix in prefixes(parents, dotted_from + 1) {
            self.kinds.insert(prefix.to_vec(), Kind::Dotted);
        }
        if is_table {
            self.kinds.insert(path.to_vec(), Kind::Inline);
        }
        Ok(())
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    text: &'a str,
    at: usize,
}

struct Inline {
    table: Table,
    key: Vec<String>,
    dotted: BTreeSet<Vec<String>>,
}

enum Frame {
    Array(Vec<Value>),
    Inline(Inline),
}

impl Reader<'_> {
    fn line_of(&self, at: usize) -> usize {
        self.bytes
            .get(..at)
            .unwrap_or_default()
            .split(|&byte| byte == b'\n')
            .count()
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn rest(&self) -> &[u8] {
        self.bytes.get(self.at..).unwrap_or_default()
    }

    fn eat(&mut self, token: &str) -> bool {
        let found = self.rest().starts_with(token.as_bytes());
        if found {
            self.at += token.len();
        }
        found
    }

    fn expect(&mut self, token: &str) -> Result<(), String> {
        self.skip_spaces();
        if self.eat(token) {
            Ok(())
        } else {
            Err(format!("expected {token:?}"))
        }
    }

    fn skip_while(&mut self, keep: impl Fn(u8) -> bool) -> usize {
        let len = self.rest().iter().take_while(|&&byte| keep(byte)).count();
        self.at += len;
        len
    }

    fn skip_spaces(&mut self) {
        self.skip_while(|byte| matches!(byte, b' ' | b'\t'));
    }

    fn skip_comment(&mut self) -> Result<(), String> {
        if self.peek() != Some(b'#') {
            return Ok(());
        }
        let line_len = self
            .rest()
            .iter()
            .take_while(|&&byte| byte != b'\n')
            .count();
        let line = self.rest().get(..line_len).unwrap_or_default();
        let comment = match line.strip_suffix(b"\r") {
            Some(comment) if line_len < self.rest().len() => comment,
            _ => line,
        };
        let control = |&byte: &u8| (byte < 0x20 && byte != b'\t') || byte == 0x7f;
        if comment.iter().any(control) {
            return Err("a control character in a comment".into());
        }
        self.at += comment.len();
        Ok(())
    }

    fn newline(&mut self) -> bool {
        self.eat("\n") || self.eat("\r\n")
    }

    fn end_of_line(&mut self) -> Result<(), String> {
        self.skip_spaces();
        self.skip_comment()?;
        if self.at == self.bytes.len() || self.newline() {
            Ok(())
        } else {
            Err("expected the end of the line".into())
        }
    }

    fn skip_space_and_lines(&mut self) -> Result<(), String> {
        // Bound: each pass reads a newline, so the text bounds the loop.
        loop {
            self.skip_spaces();
            self.skip_comment()?;
            if !self.newline() {
                return Ok(());
            }
        }
    }

    fn key_path(&mut self, terminator: &[u8]) -> Result<Vec<String>, String> {
        let mut path = Vec::new();
        for _ in 0..KEY_SEGMENTS_MAX {
            self.skip_spaces();
            path.push(self.key()?);
            self.skip_spaces();
            if !self.eat(".") {
                return match self.peek() {
                    Some(byte) if terminator.contains(&byte) => Ok(path),
                    _ => Err("expected a key's end".into()),
                };
            }
        }
        Err(format!("a key of more than {KEY_SEGMENTS_MAX} parts"))
    }

    fn key(&mut self) -> Result<String, String> {
        if self.rest().starts_with(b"\"\"\"") || self.rest().starts_with(b"\'\'\'") {
            return Err("a multi-line string as a key".into());
        }
        match self.peek() {
            Some(b'"') => self.basic_string(),
            Some(b'\'') => self.literal_string(),
            _ => {
                let start = self.at;
                if self
                    .skip_while(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-'))
                    == 0
                {
                    return Err("expected a key".into());
                }
                Ok(self.text[start..self.at].to_owned())
            }
        }
    }

    fn open(&mut self, stack: &mut Vec<Frame>) -> Result<Option<Value>, String> {
        if stack.len() == NESTING_MAX {
            return Err(format!("values nested deeper than {NESTING_MAX}"));
        }
        if self.eat("[") {
            self.skip_space_and_lines()?;
            if self.eat("]") {
                return Ok(Some(Value::Array(Vec::new())));
            }
            stack.push(Frame::Array(Vec::new()));
            return Ok(None);
        }
        self.at += 1;
        self.skip_spaces();
        if self.eat("}") {
            return Ok(Some(Value::Table(Table::new())));
        }
        let key = self.inline_key()?;
        stack.push(Frame::Inline(Inline {
            table: Table::new(),
            key,
            dotted: BTreeSet::new(),
        }));
        Ok(None)
    }

    fn value(&mut self) -> Result<Value, String> {
        let mut stack: Vec<Frame> = Vec::new();
        // Bound: each pass reads a value or an opening bracket, so the text bounds the loop.
        loop {
            let opened = match self.peek() {
                Some(b'[' | b'{') => self.open(&mut stack)?,
                _ => Some(self.scalar()?),
            };
            let Some(mut value) = opened else {
                continue;
            };
            // Bound: each pass closes a frame of the stack, which NESTING_MAX bounds.
            loop {
                let Some(frame) = stack.last_mut() else {
                    return Ok(value);
                };
                match frame {
                    Frame::Array(items) => items.push(value),
                    Frame::Inline(inline) => inline.insert(value)?,
                }
                if self.after_item(frame)? {
                    break;
                }
                value = match stack.pop() {
                    Some(Frame::Array(items)) => Value::Array(items),
                    Some(Frame::Inline(inline)) => Value::Table(inline.table),
                    None => return Err("an unbalanced value".into()),
                };
            }
        }
    }

    fn after_item(&mut self, frame: &mut Frame) -> Result<bool, String> {
        match frame {
            Frame::Array(_) => {
                self.skip_space_and_lines()?;
                if self.eat(",") {
                    self.skip_space_and_lines()?;
                    return Ok(!self.eat("]"));
                }
                if self.eat("]") {
                    return Ok(false);
                }
                Err("expected ',' or ']' in an array".into())
            }
            Frame::Inline(inline) => {
                self.skip_spaces();
                if self.eat(",") {
                    self.skip_spaces();
                    inline.key = self.inline_key()?;
                    return Ok(true);
                }
                if self.eat("}") {
                    return Ok(false);
                }
                Err("expected ',' or '}' in an inline table".into())
            }
        }
    }

    fn inline_key(&mut self) -> Result<Vec<String>, String> {
        let key = self.key_path(b"=")?;
        self.expect("=")?;
        self.skip_spaces();
        Ok(key)
    }

    fn scalar(&mut self) -> Result<Value, String> {
        if self.rest().starts_with(b"\"\"\"") {
            return self.multiline_basic().map(Value::String);
        }
        if self.rest().starts_with(b"'''") {
            return self.multiline_literal().map(Value::String);
        }
        match self.peek() {
            Some(b'"') => return self.basic_string().map(Value::String),
            Some(b'\'') => return self.literal_string().map(Value::String),
            _ => {}
        }
        let start = self.at;
        self.skip_while(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'+' | b'-' | b'_'));
        let word = &self.text[start..self.at];
        match word {
            "true" => Ok(Value::Boolean(true)),
            "false" => Ok(Value::Boolean(false)),
            _ if is_date(word) => Ok(Value::Date(word.to_owned())),
            _ => integer(word)
                .map(Value::Integer)
                .ok_or_else(|| format!("an unsupported value {word:?}")),
        }
    }

    fn basic_string(&mut self) -> Result<String, String> {
        self.at += 1;
        let mut out = String::new();
        // Bound: each pass reads a byte or an escape, so the text bounds the loop.
        loop {
            match self.peek() {
                None | Some(b'\n' | b'\r') => return Err("an unterminated string".into()),
                Some(b'"') => {
                    self.at += 1;
                    return Ok(out);
                }
                Some(b'\\') => out.push(self.escape()?),
                Some(_) => out.push(self.character()?),
            }
        }
    }

    fn multiline_basic(&mut self) -> Result<String, String> {
        self.at += 3;
        self.newline();
        let mut out = String::new();
        // Bound: each pass reads a byte, an escape or a line ending, so the text bounds the loop.
        loop {
            if self.rest().starts_with(b"\"\"\"") {
                self.at += 3;
                for _ in 0..2 {
                    if self.eat("\"") {
                        out.push('"');
                    }
                }
                return Ok(out);
            }
            match self.peek() {
                None => return Err("an unterminated string".into()),
                Some(b'\\') if self.line_ending_backslash() => self.skip_whitespace_and_lines(),
                Some(b'\\') => out.push(self.escape()?),
                Some(b'\n') => {
                    self.at += 1;
                    out.push('\n');
                }
                Some(b'\r') if self.eat("\r\n") => out.push_str("\r\n"),
                Some(_) => out.push(self.character()?),
            }
        }
    }

    fn line_ending_backslash(&self) -> bool {
        let rest = self.rest().get(1..).unwrap_or_default();
        let spaces = rest
            .iter()
            .take_while(|&&b| b == b' ' || b == b'\t')
            .count();
        let after = rest.get(spaces..).unwrap_or_default();
        after.starts_with(b"\n") || after.starts_with(b"\r\n")
    }

    fn skip_whitespace_and_lines(&mut self) {
        self.at += 1;
        // Bound: each pass consumes at least one byte of the document or stops.
        loop {
            self.skip_while(|byte| matches!(byte, b' ' | b'\t' | b'\n'));
            if !self.eat("\r\n") {
                break;
            }
        }
    }

    fn literal_string(&mut self) -> Result<String, String> {
        self.at += 1;
        let start = self.at;
        // Bound: each pass reads a byte, so the text bounds the loop.
        loop {
            match self.peek() {
                None | Some(b'\n' | b'\r') => return Err("an unterminated string".into()),
                Some(b'\'') => {
                    let text = self.text[start..self.at].to_owned();
                    self.at += 1;
                    return Ok(text);
                }
                Some(_) => {
                    self.character()?;
                }
            }
        }
    }

    fn multiline_literal(&mut self) -> Result<String, String> {
        self.at += 3;
        self.newline();
        let mut out = String::new();
        // Bound: each pass reads a byte or a line ending, so the text bounds the loop.
        loop {
            if self.rest().starts_with(b"'''") {
                self.at += 3;
                for _ in 0..2 {
                    if self.eat("'") {
                        out.push('\'');
                    }
                }
                return Ok(out);
            }
            match self.peek() {
                None => return Err("an unterminated string".into()),
                Some(b'\n') => {
                    self.at += 1;
                    out.push('\n');
                }
                Some(b'\r') if self.eat("\r\n") => out.push_str("\r\n"),
                Some(_) => out.push(self.character()?),
            }
        }
    }

    fn character(&mut self) -> Result<char, String> {
        let character = self.text[self.at..]
            .chars()
            .next()
            .ok_or("an unterminated string")?;
        if (character < ' ' && character != '\t') || character == '\u{7f}' {
            return Err("a control character in a string".into());
        }
        self.at += character.len_utf8();
        Ok(character)
    }

    fn escape(&mut self) -> Result<char, String> {
        self.at += 1;
        let code = self.peek().ok_or("an unterminated escape")?;
        self.at += 1;
        let digits = match code {
            b'b' => return Ok('\u{8}'),
            b't' => return Ok('\t'),
            b'n' => return Ok('\n'),
            b'f' => return Ok('\u{c}'),
            b'r' => return Ok('\r'),
            b'"' => return Ok('"'),
            b'\\' => return Ok('\\'),
            b'u' => 4,
            b'U' => 8,
            _ => return Err(format!("an unsupported escape \\{}", char::from(code))),
        };
        let hex = self
            .text
            .get(self.at..self.at + digits)
            .filter(|hex| hex.bytes().all(|byte| byte.is_ascii_hexdigit()))
            .ok_or("a short unicode escape")?;
        self.at += digits;
        u32::from_str_radix(hex, 16)
            .ok()
            .and_then(char::from_u32)
            .ok_or_else(|| format!("an escape of no character \\{}{hex}", char::from(code)))
    }
}

impl Inline {
    fn insert(&mut self, value: Value) -> Result<(), String> {
        let (last, parents) = self.key.split_last().ok_or("an empty key")?;
        let mut table = &mut self.table;
        for (segment, prefix) in parents.iter().zip(prefixes(&self.key, 1)) {
            let prefix = prefix.to_vec();
            let exists = table.contains_key(segment);
            if exists && !self.dotted.contains(&prefix) {
                return Err(format!("{} is defined twice", prefix.join(".")));
            }
            let entry = table
                .entry(segment.clone())
                .or_insert_with(|| Value::Table(Table::new()));
            table = match entry {
                Value::Table(child) => child,
                _ => return Err(format!("{segment} is not a table")),
            };
            self.dotted.insert(prefix);
        }
        if table.contains_key(last) {
            return Err(format!("{} is defined twice", self.key.join(".")));
        }
        table.insert(last.clone(), value);
        Ok(())
    }
}

fn prefixes(path: &[String], len_min: usize) -> impl Iterator<Item = &[String]> {
    (len_min..=path.len()).filter_map(|len| path.get(..len))
}

fn integer(word: &str) -> Option<i64> {
    let digits = word.strip_prefix(['+', '-']).unwrap_or(word);
    let bytes = digits.as_bytes();
    let well_formed = bytes.first().is_some_and(u8::is_ascii_digit)
        && bytes.last().is_some_and(u8::is_ascii_digit)
        && bytes.iter().all(|&b| b.is_ascii_digit() || b == b'_')
        && !digits.contains("__")
        && !(bytes.len() > 1 && bytes.first() == Some(&b'0'));
    if !well_formed {
        return None;
    }
    word.replace('_', "").parse().ok()
}

fn is_date(word: &str) -> bool {
    let bytes = word.as_bytes();
    let shaped = bytes.len() == 10
        && bytes.get(4) == Some(&b'-')
        && bytes.get(7) == Some(&b'-')
        && bytes
            .iter()
            .enumerate()
            .all(|(i, b)| i == 4 || i == 7 || b.is_ascii_digit());
    if !shaped {
        return false;
    }
    let number = |range: std::ops::Range<usize>| {
        word.get(range)
            .and_then(|digits| digits.parse::<u32>().ok())
            .unwrap_or(0)
    };
    let (year, month, day) = (number(0..4), number(5..7), number(8..10));
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return false,
    };
    (1..=days).contains(&day)
}

#[cfg(test)]
mod tests {
    use json::Value as Json;

    use super::{Value, parse};

    fn json(value: &Value) -> Json {
        match value {
            Value::String(text) => Json::from(text.clone()),
            Value::Integer(number) => Json::from(*number),
            Value::Boolean(flag) => Json::from(*flag),
            Value::Date(date) => json::json!({ "$date": date }),
            Value::Array(items) => Json::Array(items.iter().map(json).collect()),
            Value::Table(table) => Json::Object(
                table
                    .iter()
                    .map(|(key, value)| (key.clone(), json(value)))
                    .collect(),
            ),
        }
    }

    #[test]
    fn documents() {
        let vectors: Json = json::from_str(include_str!("../vectors/toml.json")).unwrap();
        for case in vectors["cases"].as_array().unwrap() {
            let name = case["name"].as_str().unwrap();
            let parsed = parse(case["text"].as_str().unwrap());
            match case.get("error") {
                Some(error) => assert_eq!(parsed.unwrap_err(), error.as_str().unwrap(), "{name}"),
                None => assert_eq!(
                    json(&Value::Table(parsed.unwrap())),
                    case["value"],
                    "{name}"
                ),
            }
        }
    }
}
