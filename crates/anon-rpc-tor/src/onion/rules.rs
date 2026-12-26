use alloc::vec::Vec;

use ct_base64::Alphabet;

use crate::dir::Lexer;

const BEGIN: [u8; 11] = *b"-----BEGIN ";
const TAG_END: &str = "-----";
const OPT: [u8; 4] = *b"opt ";
const B64_GROUP_CHARS: usize = 4;
const B64_GROUP_BYTES: usize = 3;
const BYTE_ORDER_MARK_LEN: usize = 3;
const BYTE_ORDER_MARKS: [[u8; BYTE_ORDER_MARK_LEN]; 2] = [[0xef, 0xbb, 0xbf], [0xef, 0xbf, 0xbe]];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NetdocError {
    ByteOrderMark,
    Nul,
    TruncatedLine,
    EmptyLine,
    BadKeyword,
    BadObjectBeginTag,
    BadObject,
    BadObjectBase64,
    UnexpectedItem,
    DuplicateItem,
    MissingItem,
    TooFewArguments,
    UnexpectedObject,
    MissingObject,
    WrongObject,
    BadArgument,
    BadObjectValue,
    BadVersion,
    WrongFirstItem,
    WrongLastItem,
    ExtraneousSpace,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Span {
    pub(crate) start: usize,
    pub(crate) end: usize,
}

impl Span {
    pub(crate) fn of(self, text: &str) -> &str {
        text.get(self.start..self.end).unwrap_or("")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Object {
    pub(crate) tag: Span,
    pub(crate) data: Span,
}

fn object_base64(data: &str) -> Result<Vec<u8>, NetdocError> {
    let text = data.replace('\n', "");
    ct_base64::decode(text.as_bytes(), Alphabet::Standard).map_err(|_| NetdocError::BadObjectBase64)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Item {
    pub(crate) keyword: Span,
    pub(crate) args: Span,
    pub(crate) object: Option<Object>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Words<'a> {
    rest: &'a str,
    tab_splits: bool,
}

impl<'a> Words<'a> {
    pub(crate) fn new(text: &'a str, tab_splits: bool) -> Self {
        Self {
            rest: text,
            tab_splits,
        }
    }

    pub(crate) fn next_word(&mut self) -> Option<&'a str> {
        let bytes = self.rest.as_bytes();
        let start = separators_end(bytes, 0, self.tab_splits);
        let end = separator_from(bytes, start, self.tab_splits);
        let word = self.rest.get(start..end).unwrap_or("");
        self.rest = self.rest.get(end..).unwrap_or("");
        if word.is_empty() { None } else { Some(word) }
    }

    pub(crate) fn nth_word(&mut self, index: usize) -> Option<&'a str> {
        let mut word = self.next_word();
        let mut skipped = 0;
        // Bound: each pass takes one word of `rest`, at most `index` passes.
        while skipped < index && word.is_some() {
            word = self.next_word();
            skipped += 1;
        }
        word
    }

    pub(crate) fn contains(&mut self, wanted: &str) -> bool {
        // Bound: each pass takes one word of `rest`.
        loop {
            match self.next_word() {
                None => return false,
                Some(word) => {
                    if *word == *wanted {
                        return true;
                    }
                }
            }
        }
    }
}

pub(crate) fn word_span(bytes: &[u8], from: usize, tab_splits: bool) -> Span {
    let start = separators_end(bytes, from, tab_splits);
    Span {
        start,
        end: separator_from(bytes, start, tab_splits),
    }
}

pub(crate) fn byte_at(bytes: &[u8], at: usize) -> u8 {
    bytes.get(at).copied().unwrap_or(0)
}

fn is_separator(byte: u8, tab_splits: bool) -> bool {
    byte == b' ' || (tab_splits && byte == b'\t')
}

fn separators_end(bytes: &[u8], from: usize, tab_splits: bool) -> usize {
    let mut at = from;
    // Bound: each pass moves past one byte of `bytes`.
    while at < bytes.len() && is_separator(byte_at(bytes, at), tab_splits) {
        at += 1;
    }
    at
}

fn separator_from(bytes: &[u8], from: usize, tab_splits: bool) -> usize {
    let mut at = from;
    // Bound: each pass moves past one byte of `bytes`.
    while at < bytes.len() && !is_separator(byte_at(bytes, at), tab_splits) {
        at += 1;
    }
    at
}

impl Item {
    pub(crate) fn keyword(self, text: &str) -> &str {
        self.keyword.of(text)
    }

    pub(crate) fn args(self, text: &str) -> Words<'_> {
        Words::new(self.args.of(text), true)
    }

    pub(crate) fn arg(self, text: &str, index: usize) -> Option<&str> {
        let mut args = self.args(text);
        args.nth_word(index)
    }

    pub(crate) fn arg_is(self, text: &str, index: usize, wanted: &str) -> bool {
        match self.arg(text, index) {
            Some(arg) => *arg == *wanted,
            None => false,
        }
    }

    pub(crate) fn has_arg(self, text: &str, wanted: &str) -> bool {
        let mut args = self.args(text);
        args.contains(wanted)
    }

    pub(crate) fn required_arg(self, text: &str, index: usize) -> Result<&str, NetdocError> {
        self.arg(text, index).ok_or(NetdocError::TooFewArguments)
    }

    pub(crate) fn object_bytes(self, text: &str, tag: &str) -> Result<Vec<u8>, NetdocError> {
        let object = self.object.ok_or(NetdocError::MissingObject)?;
        let bytes = object_base64(object.data.of(text))?;
        if *object.tag.of(text) == *tag {
            Ok(bytes)
        } else {
            Err(NetdocError::WrongObject)
        }
    }
}

fn keyword_byte_ok(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'-'
}

fn keyword_ok(keyword: &[u8], annotation_ok: bool) -> bool {
    let bare = usize::from(annotation_ok && keyword.first().copied() == Some(b'@'));
    let mut at = bare;
    // Bound: each pass moves past one byte of `keyword`.
    while at < keyword.len() && keyword_byte_ok(byte_at(keyword, at)) {
        at += 1;
    }
    !keyword.is_empty() && keyword.get(bare).copied() != Some(b'-') && at == keyword.len()
}

fn tag_ok(tag: &[u8]) -> bool {
    let mut start = 0;
    let mut ok = true;
    // Bound: each pass checks one space-separated word of `tag`.
    loop {
        let end = separator_from(tag, start, false);
        ok = ok && keyword_ok(tag.get(start..end).unwrap_or(&[]), false);
        if end >= tag.len() {
            return ok;
        }
        start = end + 1;
    }
}

const OBJECT_BYTES: [bool; 256] = object_bytes();

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn object_bytes() -> [bool; 256] {
    let mut table = [false; 256];
    let mut byte: u8 = 0;
    // Bound: the 255 byte values below `u8::MAX`, which the last line covers.
    while byte < u8::MAX {
        table[byte as usize] =
            byte.is_ascii_alphanumeric() || matches!(byte, b'+' | b'/' | b'=' | b'\n');
        byte += 1;
    }
    table
}

fn object_byte_ok(byte: u8) -> bool {
    OBJECT_BYTES
        .get(usize::from(byte))
        .copied()
        .unwrap_or(false)
}

fn object_data_ok(data: &[u8]) -> bool {
    let mut at = 0;
    // Bound: each pass moves past one byte of `data`.
    while at < data.len() && object_byte_ok(byte_at(data, at)) {
        at += 1;
    }
    at == data.len()
}

fn starts_with<const N: usize>(bytes: &[u8], prefix: [u8; N]) -> bool {
    match bytes.split_first_chunk::<N>() {
        Some((head, _)) => *head == prefix,
        None => false,
    }
}

pub(crate) struct Items<'a> {
    lexer: Lexer<'a>,
    failed: bool,
}

impl<'a> Items<'a> {
    pub(crate) fn new(text: &'a str) -> Result<Self, NetdocError> {
        let bytes = text.as_bytes();
        if starts_with(bytes, BYTE_ORDER_MARKS[0]) || starts_with(bytes, BYTE_ORDER_MARKS[1]) {
            return Err(NetdocError::ByteOrderMark);
        }
        if bytes.contains(&0) {
            return Err(NetdocError::Nul);
        }
        if !bytes.is_empty() && bytes.last().copied() != Some(b'\n') {
            return Err(NetdocError::TruncatedLine);
        }
        Ok(Self {
            lexer: Lexer::new(text),
            failed: false,
        })
    }

    pub(crate) fn next_item(&mut self) -> Option<Result<Item, NetdocError>> {
        if self.failed || self.lexer.rest().is_empty() {
            return None;
        }
        let item = self.item();
        self.failed = item.is_err();
        Some(item)
    }

    fn item(&mut self) -> Result<Item, NetdocError> {
        let start = self.lexer.position();
        let line = self.lexer.take_line().ok_or(NetdocError::TruncatedLine)?;
        if line.is_empty() {
            return Err(NetdocError::EmptyLine);
        }
        let bytes = line.as_bytes();
        let (body, annotation_ok) = if starts_with(bytes, OPT) {
            (separators_end(bytes, OPT.len(), true), false)
        } else {
            (0, true)
        };
        let keyword_end = separator_from(bytes, body, true);
        if !keyword_ok(bytes.get(body..keyword_end).unwrap_or(&[]), annotation_ok) {
            return Err(NetdocError::BadKeyword);
        }
        let args_start = separators_end(bytes, keyword_end, true);
        let object = self.object()?;
        Ok(Item {
            keyword: Span {
                start: start + body,
                end: start + keyword_end,
            },
            args: Span {
                start: start + args_start,
                end: start + line.len(),
            },
            object,
        })
    }

    fn object(&mut self) -> Result<Option<Object>, NetdocError> {
        if !starts_with(self.lexer.rest().as_bytes(), BEGIN) {
            return Ok(None);
        }
        let begin = self.lexer.position();
        let Ok(object) = self.lexer.object() else {
            return Err(NetdocError::BadObject);
        };
        if !tag_ok(object.label.as_bytes()) {
            return Err(NetdocError::BadObjectBeginTag);
        }
        if !object_data_ok(object.data.as_bytes()) {
            return Err(NetdocError::BadObjectBase64);
        }
        let tag_start = begin + BEGIN.len();
        let data_start = tag_start + object.label.len() + TAG_END.len() + 1;
        Ok(Some(Object {
            tag: Span {
                start: tag_start,
                end: tag_start + object.label.len(),
            },
            data: Span {
                start: data_start,
                end: data_start + object.data.len(),
            },
        }))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ObjectRule {
    Forbidden,
    Required,
    Optional,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Rule {
    pub(crate) required: bool,
    pub(crate) repeat: bool,
    pub(crate) args_min: usize,
    pub(crate) object: ObjectRule,
}

impl Rule {
    pub(crate) const fn new() -> Self {
        Self {
            required: false,
            repeat: false,
            args_min: 0,
            object: ObjectRule::Forbidden,
        }
    }

    #[must_use]
    pub(crate) const fn required(self) -> Self {
        Self {
            required: true,
            ..self
        }
    }

    #[must_use]
    pub(crate) const fn repeat(self) -> Self {
        Self {
            repeat: true,
            ..self
        }
    }

    #[must_use]
    pub(crate) const fn args_min(self, args_min: usize) -> Self {
        Self { args_min, ..self }
    }

    #[must_use]
    pub(crate) const fn object(self, object: ObjectRule) -> Self {
        Self { object, ..self }
    }

    fn check(&self, text: &str, item: Item) -> Result<(), NetdocError> {
        if self.args_min > 0 && item.arg(text, self.args_min - 1).is_none() {
            return Err(NetdocError::TooFewArguments);
        }
        match (self.object, item.object.is_some()) {
            (ObjectRule::Forbidden, true) => Err(NetdocError::UnexpectedObject),
            (ObjectRule::Required, false) => Err(NetdocError::MissingObject),
            _ => Ok(()),
        }
    }
}

fn all_present<const N: usize>(rules: &[Rule; N], seen: &[bool; N]) -> bool {
    let mut present = true;
    let mut index = 0;
    // Bound: each pass checks one of the `N` rules.
    while index < N {
        let required = rules.get(index).copied().unwrap_or(Rule::new()).required;
        present = present && !(required && seen.get(index).copied() == Some(false));
        index += 1;
    }
    present
}

pub(crate) struct Section<const N: usize> {
    rules: [Rule; N],
    seen: [bool; N],
    firsts: [Option<Item>; N],
}

impl<const N: usize> Section<N> {
    pub(crate) fn new(rules: [Rule; N]) -> Self {
        Self {
            rules,
            seen: [false; N],
            firsts: [None; N],
        }
    }

    pub(crate) fn add(
        &mut self,
        text: &str,
        index: Option<usize>,
        listed: bool,
        item: Item,
    ) -> Result<(), NetdocError> {
        let Some(index) = index else {
            if item.keyword(text).as_bytes().first().copied() == Some(b'@') || listed {
                return Err(NetdocError::UnexpectedItem);
            }
            if let Some(object) = item.object {
                object_base64(object.data.of(text))?;
            }
            return Ok(());
        };
        let (Some(rule), Some(seen)) = (self.rules.get(index), self.seen.get(index).copied())
        else {
            return Err(NetdocError::UnexpectedItem);
        };
        if seen && !rule.repeat {
            return Err(NetdocError::DuplicateItem);
        }
        rule.check(text, item)?;
        if !seen {
            if let Some(slot) = self.seen.get_mut(index) {
                *slot = true;
            }
            if let Some(first) = self.firsts.get_mut(index) {
                *first = Some(item);
            }
        }
        Ok(())
    }

    pub(crate) fn finish(&self) -> Result<(), NetdocError> {
        if all_present(&self.rules, &self.seen) {
            Ok(())
        } else {
            Err(NetdocError::MissingItem)
        }
    }

    pub(crate) fn get(&self, index: usize) -> Option<Item> {
        self.firsts.get(index).copied().flatten()
    }

    pub(crate) fn required(&self, index: usize) -> Result<Item, NetdocError> {
        self.get(index).ok_or(NetdocError::MissingItem)
    }
}

pub(crate) fn b64_array<const N: usize>(text: &str) -> Result<[u8; N], NetdocError> {
    if text.len() > N.div_ceil(B64_GROUP_BYTES) * B64_GROUP_CHARS {
        return Err(NetdocError::BadArgument);
    }
    let Ok(bytes) = ct_base64::decode_padding_optional(text.as_bytes()) else {
        return Err(NetdocError::BadArgument);
    };
    match bytes.try_into() {
        Ok(array) => Ok(array),
        Err(_) => Err(NetdocError::BadArgument),
    }
}

pub(crate) fn parse_unsigned(text: &str) -> Option<u64> {
    let bytes = text.as_bytes();
    let digits = if bytes.first().copied() == Some(b'+') {
        bytes.get(1..).unwrap_or_default()
    } else {
        bytes
    };
    if digits.is_empty() {
        return None;
    }
    let mut value = 0u64;
    let mut at = 0;
    // Bound: each pass reads one byte of `digits`.
    loop {
        if at >= digits.len() {
            return Some(value);
        }
        let digit = byte_at(digits, at).wrapping_sub(b'0');
        if digit > 9 {
            return None;
        }
        value = value.checked_mul(10)?.checked_add(u64::from(digit))?;
        at += 1;
    }
}
