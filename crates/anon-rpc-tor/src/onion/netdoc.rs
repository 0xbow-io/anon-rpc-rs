use alloc::vec::Vec;

use crate::onion::base64;

const BEGIN: &str = "-----BEGIN ";
const END: &str = "-----END ";
const TAG_END: &str = "-----";
const OPT: &str = "opt ";
const BYTE_ORDER_MARKS: [char; 2] = ['\u{feff}', '\u{fffe}'];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NetdocError {
    ByteOrderMark,
    Nul,
    TruncatedLine,
    EmptyLine,
    BadKeyword,
    BadObjectBeginTag,
    BadObjectEndTag,
    MismatchedObjectTag,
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
pub(crate) struct Object<'a> {
    pub(crate) tag: &'a str,
    pub(crate) data: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Item<'a> {
    pub(crate) keyword: &'a str,
    pub(crate) keyword_offset: usize,
    pub(crate) args: &'a str,
    pub(crate) args_end: usize,
    pub(crate) object: Option<Object<'a>>,
}

impl<'a> Item<'a> {
    pub(crate) fn args(&self) -> impl Iterator<Item = &'a str> + use<'a> {
        self.args.split(is_space).filter(|arg| !arg.is_empty())
    }

    pub(crate) fn arg(&self, index: usize) -> Option<&'a str> {
        self.args().nth(index)
    }

    pub(crate) fn required_arg(&self, index: usize) -> Result<&'a str, NetdocError> {
        self.arg(index).ok_or(NetdocError::TooFewArguments)
    }

    pub(crate) fn object_bytes(&self, tag: &str) -> Result<Vec<u8>, NetdocError> {
        let object = self.object.ok_or(NetdocError::MissingObject)?;
        let bytes = base64::decode_object(object.data).map_err(|_| NetdocError::BadObjectBase64)?;
        if object.tag == tag {
            Ok(bytes)
        } else {
            Err(NetdocError::WrongObject)
        }
    }
}

fn is_space(char: char) -> bool {
    char == ' ' || char == '\t'
}

fn keyword_ok(keyword: &str, annotation_ok: bool) -> bool {
    let bare = if annotation_ok {
        keyword.strip_prefix('@').unwrap_or(keyword)
    } else {
        keyword
    };
    !keyword.is_empty()
        && !bare.starts_with('-')
        && bare
            .chars()
            .all(|char| char.is_ascii_alphanumeric() || char == '-')
}

fn tag_ok(tag: &str) -> bool {
    tag.split(' ').all(|word| keyword_ok(word, false))
}

fn base64_line_ok(line: &str) -> bool {
    line.bytes().all(base64::object_char_ok)
}

pub(crate) struct Items<'a> {
    text: &'a str,
    offset: usize,
    failed: bool,
}

impl<'a> Items<'a> {
    pub(crate) fn new(text: &'a str) -> Result<Self, NetdocError> {
        if text
            .chars()
            .next()
            .is_some_and(|first| BYTE_ORDER_MARKS.contains(&first))
        {
            return Err(NetdocError::ByteOrderMark);
        }
        if text.as_bytes().contains(&0) {
            return Err(NetdocError::Nul);
        }
        Ok(Self {
            text,
            offset: 0,
            failed: false,
        })
    }

    fn rest(&self) -> &'a str {
        self.text.get(self.offset..).unwrap_or("")
    }

    fn line(&mut self) -> Result<(usize, &'a str), NetdocError> {
        let start = self.offset;
        let rest = self.rest();
        let Some(newline) = rest.find('\n') else {
            self.offset = self.text.len();
            return Err(NetdocError::TruncatedLine);
        };
        self.offset = start + newline + 1;
        Ok((start, rest.get(..newline).unwrap_or("")))
    }

    fn item(&mut self) -> Result<Item<'a>, NetdocError> {
        let (start, line) = self.line()?;
        if line.is_empty() {
            return Err(NetdocError::EmptyLine);
        }
        let (body, annotation_ok) = match line.strip_prefix(OPT) {
            Some(rest) => (rest.trim_start_matches(is_space), false),
            None => (line, true),
        };
        let (keyword, args) = match body.split_once(is_space) {
            Some((keyword, args)) => (keyword, args.trim_start_matches(is_space)),
            None => (body, ""),
        };
        if !keyword_ok(keyword, annotation_ok) {
            return Err(NetdocError::BadKeyword);
        }
        let keyword_offset = start + (line.len() - body.len());
        let args_end = start + line.len();
        let object = self.object()?;
        Ok(Item {
            keyword,
            keyword_offset,
            args,
            args_end,
            object,
        })
    }

    fn object(&mut self) -> Result<Option<Object<'a>>, NetdocError> {
        if !self.rest().starts_with(BEGIN) {
            return Ok(None);
        }
        let (_, line) = self.line()?;
        let tag = line
            .strip_prefix(BEGIN)
            .and_then(|rest| rest.strip_suffix(TAG_END))
            .filter(|tag| line.ends_with(TAG_END) && tag_ok(tag))
            .ok_or(NetdocError::BadObjectBeginTag)?;
        let data_start = self.offset;
        // Bound: each pass consumes one line of the text, and `line` fails at its end.
        let (data_end, end_line) = loop {
            let (start, line) = self.line()?;
            if line.starts_with(END) {
                break (start, line);
            }
            if !base64_line_ok(line) {
                return Err(NetdocError::BadObjectBase64);
            }
        };
        if !end_line.ends_with(TAG_END) {
            return Err(NetdocError::BadObjectEndTag);
        }
        let end_tag = end_line
            .get(END.len()..end_line.len() - TAG_END.len())
            .ok_or(NetdocError::BadObjectEndTag)?;
        if end_tag != tag {
            return Err(NetdocError::MismatchedObjectTag);
        }
        let data = self
            .text
            .get(data_start..data_end)
            .ok_or(NetdocError::BadObjectBase64)?;
        Ok(Some(Object { tag, data }))
    }
}

impl<'a> Iterator for Items<'a> {
    type Item = Result<Item<'a>, NetdocError>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.failed || self.offset >= self.text.len() {
            return None;
        }
        let item = self.item();
        self.failed = item.is_err();
        Some(item)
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
    pub(crate) keyword: &'static str,
    pub(crate) required: bool,
    pub(crate) repeat: bool,
    pub(crate) args_min: usize,
    pub(crate) object: ObjectRule,
}

impl Rule {
    pub(crate) const fn new(keyword: &'static str) -> Self {
        Self {
            keyword,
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

    fn check(&self, item: &Item<'_>) -> Result<(), NetdocError> {
        if item.args().count() < self.args_min {
            return Err(NetdocError::TooFewArguments);
        }
        match (self.object, item.object.is_some()) {
            (ObjectRule::Forbidden, true) => Err(NetdocError::UnexpectedObject),
            (ObjectRule::Required, false) => Err(NetdocError::MissingObject),
            _ => Ok(()),
        }
    }
}

pub(crate) struct Section<'a, const N: usize> {
    rules: &'static [Rule; N],
    document: &'static [&'static str],
    counts: [u32; N],
    items: Vec<(usize, Item<'a>)>,
}

impl<'a, const N: usize> Section<'a, N> {
    pub(crate) fn new(rules: &'static [Rule; N], document: &'static [&'static str]) -> Self {
        Self {
            rules,
            document,
            counts: [0; N],
            items: Vec::new(),
        }
    }

    pub(crate) fn add(&mut self, item: Item<'a>) -> Result<(), NetdocError> {
        let known = self
            .rules
            .iter()
            .position(|rule| rule.keyword == item.keyword);
        let Some(index) = known else {
            if item.keyword.starts_with('@') || self.document.contains(&item.keyword) {
                return Err(NetdocError::UnexpectedItem);
            }
            if let Some(object) = item.object {
                base64::decode_object(object.data).map_err(|_| NetdocError::BadObjectBase64)?;
            }
            return Ok(());
        };
        let rule = self.rules.get(index).ok_or(NetdocError::UnexpectedItem)?;
        let count = self
            .counts
            .get_mut(index)
            .ok_or(NetdocError::UnexpectedItem)?;
        *count = count.saturating_add(1);
        if *count > 1 && !rule.repeat {
            return Err(NetdocError::DuplicateItem);
        }
        rule.check(&item)?;
        self.items.push((index, item));
        Ok(())
    }

    pub(crate) fn finish(&self) -> Result<(), NetdocError> {
        for (rule, &count) in self.rules.iter().zip(&self.counts) {
            if rule.required && count == 0 {
                return Err(NetdocError::MissingItem);
            }
        }
        Ok(())
    }

    pub(crate) fn all(&self, index: usize) -> impl Iterator<Item = &Item<'a>> {
        self.items
            .iter()
            .filter(move |(rule, _)| *rule == index)
            .map(|(_, item)| item)
    }

    pub(crate) fn get(&self, index: usize) -> Option<&Item<'a>> {
        self.all(index).next()
    }

    pub(crate) fn required(&self, index: usize) -> Result<&Item<'a>, NetdocError> {
        self.get(index).ok_or(NetdocError::MissingItem)
    }
}

pub(crate) fn parse_unsigned(text: &str) -> Option<u64> {
    let digits = text.strip_prefix('+').unwrap_or(text);
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    let mut value = 0u64;
    for byte in digits.bytes() {
        value = value.checked_mul(10)?.checked_add(u64::from(byte - b'0'))?;
    }
    Some(value)
}
