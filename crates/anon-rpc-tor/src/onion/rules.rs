use alloc::vec::Vec;

use ct_base64::Alphabet;

use crate::dir::Lexer;

const BEGIN: &str = "-----BEGIN ";
const OPT: &str = "opt ";
const B64_GROUP_CHARS: usize = 4;
const B64_GROUP_BYTES: usize = 3;
const BYTE_ORDER_MARKS: [char; 2] = ['\u{feff}', '\u{fffe}'];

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
pub(crate) struct Object<'a> {
    pub(crate) tag: &'a str,
    pub(crate) data: &'a str,
}

impl Object<'_> {
    fn bytes(&self) -> Result<Vec<u8>, NetdocError> {
        let text = self.data.replace('\n', "");
        ct_base64::decode(text.as_bytes(), Alphabet::Standard)
            .map_err(|_| NetdocError::BadObjectBase64)
    }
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
        let bytes = object.bytes()?;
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

pub(crate) struct Items<'a> {
    lexer: Lexer<'a>,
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
        if !text.is_empty() && !text.ends_with('\n') {
            return Err(NetdocError::TruncatedLine);
        }
        Ok(Self {
            lexer: Lexer::new(text),
            failed: false,
        })
    }

    fn item(&mut self) -> Result<Item<'a>, NetdocError> {
        let start = self.lexer.position();
        let line = self.lexer.take_line().ok_or(NetdocError::TruncatedLine)?;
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
        let object = self.object()?;
        Ok(Item {
            keyword,
            keyword_offset: start + (line.len() - body.len()),
            args,
            args_end: start + line.len(),
            object,
        })
    }

    fn object(&mut self) -> Result<Option<Object<'a>>, NetdocError> {
        if !self.lexer.rest().starts_with(BEGIN) {
            return Ok(None);
        }
        let object = self.lexer.object().map_err(|_| NetdocError::BadObject)?;
        if !tag_ok(object.label) {
            return Err(NetdocError::BadObjectBeginTag);
        }
        if !object.data.bytes().all(object_byte_ok) {
            return Err(NetdocError::BadObjectBase64);
        }
        Ok(Some(Object {
            tag: object.label,
            data: object.data,
        }))
    }
}

impl<'a> Iterator for Items<'a> {
    type Item = Result<Item<'a>, NetdocError>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.failed || self.lexer.rest().is_empty() {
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
                object.bytes()?;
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

pub(crate) fn b64_array<const N: usize>(text: &str) -> Result<[u8; N], NetdocError> {
    if text.len() > N.div_ceil(B64_GROUP_BYTES) * B64_GROUP_CHARS {
        return Err(NetdocError::BadArgument);
    }
    ct_base64::decode_padding_optional(text.as_bytes())
        .map_err(|_| NetdocError::BadArgument)?
        .try_into()
        .map_err(|_| NetdocError::BadArgument)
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
