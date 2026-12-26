use std::borrow::Cow;
use std::collections::BTreeSet;
use std::fmt;

use crate::de::{self, Decode};
use crate::error::{Error, Result};
use crate::read::Parser;
use crate::ser::{Encode, Writer};

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct RawValue {
    json: Box<str>,
}

impl RawValue {
    #[must_use]
    pub fn get(&self) -> &str {
        &self.json
    }

    pub fn from_string(json: String) -> Result<Box<Self>> {
        crate::check(&json)?;
        Ok(Box::new(Self {
            json: json.into_boxed_str(),
        }))
    }

    pub(crate) fn from_checked(json: Cow<'_, str>) -> Self {
        Self {
            json: json.into_owned().into_boxed_str(),
        }
    }
}

impl fmt::Debug for RawValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("RawValue")
            .field(&format_args!("{}", self.json))
            .finish()
    }
}

impl fmt::Display for RawValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.json)
    }
}

impl Decode for RawValue {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        if parser.peek().is_none() {
            return Err(parser.eof_value());
        }
        de::decode_raw(parser).map(Self::from_checked)
    }
}

impl Encode for RawValue {
    fn encode(&self, writer: &mut Writer) {
        writer.raw(&self.json);
    }
}

pub fn to_raw_value<T: Encode + ?Sized>(value: &T) -> Result<Box<RawValue>, Error> {
    Ok(Box::new(RawValue {
        json: crate::encode_string(value).into_boxed_str(),
    }))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RawSpan<'a> {
    json: &'a str,
}

impl<'a> RawSpan<'a> {
    pub fn read(src: &'a str) -> Result<Self> {
        let mut parser = Parser::new(src);
        let read = span_of(&mut parser).and_then(|json| parser.finish().map(|()| json));
        parser.release();
        match read {
            Ok(json) => Ok(Self { json }),
            Err(error) => Err(error.locate(src.as_bytes())),
        }
    }

    #[must_use]
    pub const fn get(self) -> &'a str {
        self.json
    }

    #[must_use]
    pub fn is_null(self) -> bool {
        self.json == "null"
    }

    pub fn decode<T: Decode>(self) -> Result<T> {
        crate::from_str(self.json)
    }

    pub fn decode_as_value<T: Decode>(self) -> Result<T> {
        crate::from_str_as_value(self.json)
    }

    pub fn members(self) -> Result<Option<RawMembers<'a>>> {
        if !self.json.starts_with('{') {
            return Ok(None);
        }
        RawMembers::read(self.json).map(Some)
    }

    pub fn elements(self) -> Result<Option<Vec<Self>>> {
        if !self.json.starts_with('[') {
            return Ok(None);
        }
        let mut elements = Vec::new();
        let mut parser = Parser::new(self.json);
        let read = de::decode_seq(&mut parser, &mut |parser| {
            let json = span_of(parser)?;
            elements.push(RawSpan { json });
            Ok(())
        });
        parser.release();
        read.map_err(|error| error.locate(self.json.as_bytes()))?;
        Ok(Some(elements))
    }

    #[must_use]
    pub fn to_raw_value(self) -> RawValue {
        RawValue::from_checked(Cow::Borrowed(self.json))
    }
}

type Members<'a> = Vec<(Cow<'a, str>, RawSpan<'a>)>;

fn members_of<'a>(parser: &mut Parser<'a>) -> Result<Members<'a>> {
    match parser.peek() {
        Some(b'{') => parser.enter()?,
        Some(_) => return Err(parser.invalid_type("an object")),
        None => return Err(parser.eof_value()),
    }
    let mut members = Vec::new();
    let mut seen = None;
    let mut first = true;
    let read = (|| {
        // Bound: each pass reads one member of the text, which holds finitely many.
        while let Some(key) = parser.next_key(&mut first)? {
            parser.colon()?;
            if repeats(&members, &mut seen, &key) {
                return Err(Error::duplicate_field(&key));
            }
            let json = span_of(parser)?;
            members.push((key, RawSpan { json }));
        }
        Ok(())
    })();
    match read {
        Ok(()) => parser.end_object().map(|()| members),
        Err(error) => Err(parser.failed_in_object(error)),
    }
}

const LINEAR_KEYS: usize = 16;

#[expect(
    clippy::ptr_arg,
    reason = "the set clones the key with its borrow of the input"
)]
fn repeats<'a>(
    members: &Members<'a>,
    seen: &mut Option<BTreeSet<Cow<'a, str>>>,
    key: &Cow<'a, str>,
) -> bool {
    if let Some(seen) = seen {
        return !seen.insert(key.clone());
    }
    if members.iter().any(|(name, _)| name == key) {
        return true;
    }
    if members.len() >= LINEAR_KEYS {
        let names = members.iter().map(|(name, _)| name.clone());
        let names = names.chain([key.clone()]).collect::<BTreeSet<_>>();
        assert_eq!(names.len(), members.len() + 1, "the keys so far differ");
        *seen = Some(names);
    }
    false
}

fn span_of<'a>(parser: &mut Parser<'a>) -> Result<&'a str> {
    if parser.peek().is_none() {
        return Err(parser.eof_value());
    }
    match parser.raw_value()? {
        Cow::Borrowed(json) => {
            assert!(!json.is_empty(), "a value's span holds its text");
            Ok(json)
        }
        Cow::Owned(_) => Err(Error::custom("a raw span of a value that holds no text")),
    }
}

impl fmt::Debug for RawSpan<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("RawSpan(..)")
    }
}

impl Encode for RawSpan<'_> {
    fn encode(&self, writer: &mut Writer) {
        writer.raw(self.json);
    }
}

#[derive(Clone, Debug, Default)]
pub struct RawMembers<'a> {
    members: Vec<(Cow<'a, str>, RawSpan<'a>)>,
}

impl<'a> RawMembers<'a> {
    pub fn read(src: &'a str) -> Result<Self> {
        let mut parser = Parser::new(src);
        let read = members_of(&mut parser).and_then(|members| parser.finish().map(|()| members));
        parser.release();
        match read {
            Ok(members) => Ok(Self { members }),
            Err(error) => Err(error.locate(src.as_bytes())),
        }
    }

    #[must_use]
    pub fn get(&self, key: &str) -> Option<RawSpan<'a>> {
        self.members
            .iter()
            .find(|(name, _)| *name == key)
            .map(|(_, span)| *span)
    }

    #[must_use]
    pub fn contains_key(&self, key: &str) -> bool {
        self.members.iter().any(|(name, _)| *name == key)
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.members.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, RawSpan<'a>)> {
        self.members.iter().map(|(name, span)| (&**name, *span))
    }
}
