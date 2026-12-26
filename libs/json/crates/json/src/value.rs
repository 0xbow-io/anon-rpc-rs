use std::borrow::Cow;
use std::fmt;
use std::ops;

use crate::de::{self, Decode};
use crate::error::{Error, Result};
use crate::map::Map;
use crate::number::{Num, Number};
use crate::read::Parser;
use crate::ser::{Encode, Writer};

mod decode;

pub(crate) use decode::{Pools, decode_value, decode_written};

pub use crate::map::Map as ValueMap;
pub use crate::number::Number as ValueNumber;
pub use crate::raw::{RawValue, to_raw_value};

const ENCODED_LEN_PENDING: usize = 32;

struct Pending<'v> {
    held: [Option<&'v Value>; ENCODED_LEN_PENDING],
    len: usize,
    spilled: Vec<&'v Value>,
}

impl<'v> Pending<'v> {
    const fn new() -> Self {
        Self {
            held: [None; ENCODED_LEN_PENDING],
            len: 0,
            spilled: Vec::new(),
        }
    }

    fn push(&mut self, value: &'v Value) {
        match self.held.get_mut(self.len) {
            Some(slot) => {
                *slot = Some(value);
                self.len += 1;
            }
            None => self.spilled.push(value),
        }
    }

    fn pop(&mut self) -> Option<&'v Value> {
        if let Some(value) = self.spilled.pop() {
            return Some(value);
        }
        self.len = self.len.checked_sub(1)?;
        self.held.get_mut(self.len).and_then(Option::take)
    }
}

fn count_len<'v>(value: &'v Value, len: &mut usize, pending: &mut Pending<'v>) {
    *len += match value {
        Value::Null => "null".len(),
        Value::Bool(true) => "true".len(),
        Value::Bool(false) => "false".len(),
        Value::Number(number) => number.text_len(),
        Value::String(text) => r#""""#.len() + text.len(),
        Value::Array(_) | Value::Object(_) => {
            pending.push(value);
            0
        }
    };
}

#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub enum Value {
    #[default]
    Null,
    Bool(bool),
    Number(Number),
    String(String),
    Array(Vec<Value>),
    Object(Map<String, Value>),
}

impl Value {
    #[must_use]
    pub fn unescaped_len(&self) -> usize {
        let mut len = 0;
        let mut pending = Pending::new();
        count_len(self, &mut len, &mut pending);
        // Bound: each nested array and object is counted once.
        while let Some(value) = pending.pop() {
            match value {
                Self::Array(items) => {
                    len += "[]".len() + items.len().saturating_sub(1);
                    for item in items {
                        count_len(item, &mut len, &mut pending);
                    }
                }
                Self::Object(members) => {
                    len += "{}".len() + members.len().saturating_sub(1);
                    let mut entry = |key: &str, member| {
                        len += r#""":"#.len() + key.len();
                        count_len(member, &mut len, &mut pending);
                    };
                    if let Some(entries) = members.as_small() {
                        for (key, member) in entries {
                            entry(key, member);
                        }
                    } else {
                        for (key, member) in members {
                            entry(key, member);
                        }
                    }
                }
                Self::Null | Self::Bool(_) | Self::Number(_) | Self::String(_) => {}
            }
        }
        len
    }

    pub fn get<I: Index>(&self, index: I) -> Option<&Self> {
        index.index_into(self)
    }

    pub fn get_mut<I: Index>(&mut self, index: I) -> Option<&mut Self> {
        index.index_into_mut(self)
    }

    #[must_use]
    pub const fn is_object(&self) -> bool {
        matches!(self, Self::Object(_))
    }

    #[must_use]
    pub const fn as_object(&self) -> Option<&Map<String, Self>> {
        match self {
            Self::Object(map) => Some(map),
            _ => None,
        }
    }

    pub const fn as_object_mut(&mut self) -> Option<&mut Map<String, Self>> {
        match self {
            Self::Object(map) => Some(map),
            _ => None,
        }
    }

    #[must_use]
    pub const fn is_array(&self) -> bool {
        matches!(self, Self::Array(_))
    }

    #[must_use]
    pub const fn as_array(&self) -> Option<&Vec<Self>> {
        match self {
            Self::Array(values) => Some(values),
            _ => None,
        }
    }

    pub const fn as_array_mut(&mut self) -> Option<&mut Vec<Self>> {
        match self {
            Self::Array(values) => Some(values),
            _ => None,
        }
    }

    #[must_use]
    pub const fn is_string(&self) -> bool {
        matches!(self, Self::String(_))
    }

    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(text) => Some(text),
            _ => None,
        }
    }

    #[must_use]
    pub const fn is_number(&self) -> bool {
        matches!(self, Self::Number(_))
    }

    #[must_use]
    pub const fn as_number(&self) -> Option<&Number> {
        match self {
            Self::Number(number) => Some(number),
            _ => None,
        }
    }

    #[must_use]
    pub const fn is_i64(&self) -> bool {
        match self {
            Self::Number(number) => number.is_i64(),
            _ => false,
        }
    }

    #[must_use]
    pub const fn is_u64(&self) -> bool {
        match self {
            Self::Number(number) => number.is_u64(),
            _ => false,
        }
    }

    #[must_use]
    pub const fn is_f64(&self) -> bool {
        match self {
            Self::Number(number) => number.is_f64(),
            _ => false,
        }
    }

    #[must_use]
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Number(number) => number.as_i64(),
            _ => None,
        }
    }

    #[must_use]
    pub const fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Number(number) => number.as_u64(),
            _ => None,
        }
    }

    #[must_use]
    pub const fn as_f64(&self) -> Option<f64> {
        match self {
            Self::Number(number) => number.as_f64(),
            _ => None,
        }
    }

    #[must_use]
    pub const fn is_boolean(&self) -> bool {
        matches!(self, Self::Bool(_))
    }

    #[must_use]
    pub const fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(value) => Some(*value),
            _ => None,
        }
    }

    #[must_use]
    pub const fn is_null(&self) -> bool {
        matches!(self, Self::Null)
    }

    #[must_use]
    pub const fn as_null(&self) -> Option<()> {
        match self {
            Self::Null => Some(()),
            _ => None,
        }
    }

    #[must_use]
    pub fn pointer(&self, pointer: &str) -> Option<&Self> {
        if pointer.is_empty() {
            return Some(self);
        }
        let rest = pointer.strip_prefix('/')?;
        rest.split('/')
            .map(|token| token.replace("~1", "/").replace("~0", "~"))
            .try_fold(self, |target, token| match target {
                Self::Object(map) => map.get(&token),
                Self::Array(values) => parse_index(&token).and_then(|index| values.get(index)),
                _ => None,
            })
    }

    pub fn pointer_mut(&mut self, pointer: &str) -> Option<&mut Self> {
        if pointer.is_empty() {
            return Some(self);
        }
        let rest = pointer.strip_prefix('/')?;
        rest.split('/')
            .map(|token| token.replace("~1", "/").replace("~0", "~"))
            .try_fold(self, |target, token| match target {
                Self::Object(map) => map.get_mut(&token),
                Self::Array(values) => {
                    parse_index(&token).and_then(move |index| values.get_mut(index))
                }
                _ => None,
            })
    }

    #[must_use = "to clear the value without taking it, assign `Value::Null`"]
    pub fn take(&mut self) -> Self {
        std::mem::take(self)
    }

    pub const fn sort_all_objects(&mut self) {}

    const fn kind(&self) -> &'static str {
        match self {
            Self::Null => "null",
            Self::Bool(_) => "boolean",
            Self::Number(_) => "number",
            Self::String(_) => "string",
            Self::Array(_) => "array",
            Self::Object(_) => "object",
        }
    }
}

fn parse_index(token: &str) -> Option<usize> {
    if token.starts_with('+') || (token.starts_with('0') && token.len() != 1) {
        return None;
    }
    token.parse().ok()
}

pub trait Index: private::Sealed {
    #[doc(hidden)]
    fn index_into<'v>(&self, value: &'v Value) -> Option<&'v Value>;
    #[doc(hidden)]
    fn index_into_mut<'v>(&self, value: &'v mut Value) -> Option<&'v mut Value>;
    #[doc(hidden)]
    fn index_or_insert<'v>(&self, value: &'v mut Value) -> &'v mut Value;
}

impl Index for usize {
    fn index_into<'v>(&self, value: &'v Value) -> Option<&'v Value> {
        match value {
            Value::Array(values) => values.get(*self),
            _ => None,
        }
    }

    fn index_into_mut<'v>(&self, value: &'v mut Value) -> Option<&'v mut Value> {
        match value {
            Value::Array(values) => values.get_mut(*self),
            _ => None,
        }
    }

    #[expect(
        clippy::panic,
        reason = "indexing out of range panics, as serde_json's does"
    )]
    fn index_or_insert<'v>(&self, value: &'v mut Value) -> &'v mut Value {
        let kind = value.kind();
        match value {
            Value::Array(values) => {
                let length = values.len();
                values.get_mut(*self).unwrap_or_else(|| {
                    panic!("cannot access index {self} of JSON array of length {length}")
                })
            }
            _ => panic!("cannot access index {self} of JSON {kind}"),
        }
    }
}

impl Index for str {
    fn index_into<'v>(&self, value: &'v Value) -> Option<&'v Value> {
        match value {
            Value::Object(map) => map.get(self),
            _ => None,
        }
    }

    fn index_into_mut<'v>(&self, value: &'v mut Value) -> Option<&'v mut Value> {
        match value {
            Value::Object(map) => map.get_mut(self),
            _ => None,
        }
    }

    #[expect(
        clippy::panic,
        reason = "indexing a non-object panics, as serde_json's does"
    )]
    fn index_or_insert<'v>(&self, value: &'v mut Value) -> &'v mut Value {
        if value.is_null() {
            *value = Value::Object(Map::new());
        }
        let kind = value.kind();
        match value {
            Value::Object(map) => map.entry(self.to_owned()).or_insert(Value::Null),
            _ => panic!("cannot access key {self:?} in JSON {kind}"),
        }
    }
}

impl Index for String {
    fn index_into<'v>(&self, value: &'v Value) -> Option<&'v Value> {
        self.as_str().index_into(value)
    }

    fn index_into_mut<'v>(&self, value: &'v mut Value) -> Option<&'v mut Value> {
        self.as_str().index_into_mut(value)
    }

    fn index_or_insert<'v>(&self, value: &'v mut Value) -> &'v mut Value {
        self.as_str().index_or_insert(value)
    }
}

impl<T: ?Sized + Index> Index for &T {
    fn index_into<'v>(&self, value: &'v Value) -> Option<&'v Value> {
        (**self).index_into(value)
    }

    fn index_into_mut<'v>(&self, value: &'v mut Value) -> Option<&'v mut Value> {
        (**self).index_into_mut(value)
    }

    fn index_or_insert<'v>(&self, value: &'v mut Value) -> &'v mut Value {
        (**self).index_or_insert(value)
    }
}

mod private {
    pub trait Sealed {}
    impl Sealed for usize {}
    impl Sealed for str {}
    impl Sealed for String {}
    impl<T: ?Sized + Sealed> Sealed for &T {}
}

static NULL: Value = Value::Null;

impl<I: Index> ops::Index<I> for Value {
    type Output = Self;

    fn index(&self, index: I) -> &Self {
        index.index_into(self).unwrap_or(&NULL)
    }
}

impl<I: Index> ops::IndexMut<I> for Value {
    fn index_mut(&mut self, index: I) -> &mut Self {
        index.index_or_insert(self)
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Null => formatter.write_str("Null"),
            Self::Bool(value) => write!(formatter, "Bool({value})"),
            Self::Number(number) => fmt::Debug::fmt(number, formatter),
            Self::String(text) => write!(formatter, "String({text:?})"),
            Self::Array(values) => {
                formatter.write_str("Array ")?;
                fmt::Debug::fmt(values, formatter)
            }
            Self::Object(map) => {
                formatter.write_str("Object ")?;
                fmt::Debug::fmt(map, formatter)
            }
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = crate::encode_string(self);
        if formatter.alternate() {
            formatter.write_str(&crate::ser::pretty(&text))
        } else {
            formatter.write_str(&text)
        }
    }
}

impl std::str::FromStr for Value {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self> {
        crate::from_str(text)
    }
}

macro_rules! from_integer {
    ($($ty:ty),*) => {$(
        impl From<$ty> for Value {
            fn from(value: $ty) -> Self {
                Self::Number(Number::from(value))
            }
        }
    )*};
}

from_integer!(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize);

impl From<f64> for Value {
    fn from(value: f64) -> Self {
        Number::from_f64(value).map_or(Self::Null, Self::Number)
    }
}

impl From<f32> for Value {
    fn from(value: f32) -> Self {
        Self::from(f64::from(value))
    }
}

impl From<bool> for Value {
    fn from(value: bool) -> Self {
        Self::Bool(value)
    }
}

impl From<String> for Value {
    fn from(value: String) -> Self {
        Self::String(value)
    }
}

impl From<&str> for Value {
    fn from(value: &str) -> Self {
        Self::String(value.to_owned())
    }
}

impl From<&String> for Value {
    fn from(value: &String) -> Self {
        Self::String(value.clone())
    }
}

impl From<Cow<'_, str>> for Value {
    fn from(value: Cow<'_, str>) -> Self {
        Self::String(value.into_owned())
    }
}

impl From<Number> for Value {
    fn from(value: Number) -> Self {
        Self::Number(value)
    }
}

impl From<Map<String, Self>> for Value {
    fn from(value: Map<String, Self>) -> Self {
        Self::Object(value)
    }
}

impl<T: Into<Self>> From<Vec<T>> for Value {
    fn from(values: Vec<T>) -> Self {
        Self::Array(values.into_iter().map(Into::into).collect())
    }
}

impl<T: Clone + Into<Self>> From<&[T]> for Value {
    fn from(values: &[T]) -> Self {
        Self::Array(values.iter().cloned().map(Into::into).collect())
    }
}

impl<T: Into<Self>> From<Option<T>> for Value {
    fn from(value: Option<T>) -> Self {
        value.map_or(Self::Null, Into::into)
    }
}

impl From<()> for Value {
    fn from((): ()) -> Self {
        Self::Null
    }
}

impl<T: Into<Self>> FromIterator<T> for Value {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        Self::Array(iter.into_iter().map(Into::into).collect())
    }
}

impl<K: Into<String>, V: Into<Self>> FromIterator<(K, V)> for Value {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        Self::Object(
            iter.into_iter()
                .map(|(key, value)| (key.into(), value.into()))
                .collect(),
        )
    }
}

macro_rules! eq_number {
    ($ty:ty => $as:ident, |$other:ident| $widen:expr) => {
        impl PartialEq<$ty> for Value {
            fn eq(&self, other: &$ty) -> bool {
                let $other = *other;
                self.$as().is_some_and(|value| value == $widen)
            }
        }

        impl PartialEq<$ty> for &Value {
            fn eq(&self, other: &$ty) -> bool {
                (**self) == *other
            }
        }

        impl PartialEq<Value> for $ty {
            fn eq(&self, other: &Value) -> bool {
                other == self
            }
        }
    };
}

eq_number!(i8 => as_i64, |other| i64::from(other));
eq_number!(i16 => as_i64, |other| i64::from(other));
eq_number!(i32 => as_i64, |other| i64::from(other));
eq_number!(i64 => as_i64, |other| other);
eq_number!(isize => as_i64, |other| other as i64);
eq_number!(u8 => as_u64, |other| u64::from(other));
eq_number!(u16 => as_u64, |other| u64::from(other));
eq_number!(u32 => as_u64, |other| u64::from(other));
eq_number!(u64 => as_u64, |other| other);
eq_number!(usize => as_u64, |other| other as u64);
eq_number!(f32 => as_f64, |other| f64::from(other));
eq_number!(f64 => as_f64, |other| other);

impl PartialEq<bool> for Value {
    fn eq(&self, other: &bool) -> bool {
        self.as_bool() == Some(*other)
    }
}

impl PartialEq<Value> for bool {
    fn eq(&self, other: &Value) -> bool {
        other == self
    }
}

impl PartialEq<str> for Value {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == Some(other)
    }
}

impl PartialEq<&str> for Value {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == Some(*other)
    }
}

impl PartialEq<String> for Value {
    fn eq(&self, other: &String) -> bool {
        self.as_str() == Some(other.as_str())
    }
}

impl PartialEq<Value> for str {
    fn eq(&self, other: &Value) -> bool {
        other == self
    }
}

impl PartialEq<Value> for &str {
    fn eq(&self, other: &Value) -> bool {
        other == self
    }
}

impl PartialEq<Value> for String {
    fn eq(&self, other: &Value) -> bool {
        other == self
    }
}

pub(crate) fn number_value(parsed: Num) -> Number {
    if let Num::F64(value) = parsed {
        assert!(
            value.is_finite(),
            "the parser read a float that is not finite"
        );
    }
    Number::from(parsed)
}

impl Decode for Value {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        decode_value(parser)
    }
}

impl Decode for Map<String, Value> {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        if parser.skip_key.is_none()
            && let Some(map) = parser.tree().and_then(crate::tree::Tree::take_object)
        {
            return Ok(map);
        }
        let mut out = Self::new();
        de::decode_map(parser, &mut |parser, key| {
            if out.contains_key(&key) {
                return Err(Error::duplicate_field(&key));
            }
            out.insert(key, decode_value(parser)?);
            Ok(())
        })?;
        Ok(out)
    }
}

impl Decode for Number {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        match parser.peek() {
            Some(b'-' | b'0'..=b'9') => Ok(number_value(parser.number()?)),
            Some(_) => Err(parser.invalid_type("a JSON number")),
            None => Err(parser.eof_value()),
        }
    }
}

impl Encode for Value {
    fn encode(&self, writer: &mut Writer) {
        match self {
            Self::Null => writer.null(),
            Self::Bool(item) => writer.bool(*item),
            Self::Number(number) => writer.number(number),
            Self::String(text) => writer.str(text),
            Self::Array(values) => {
                let values = values.as_slice();
                writer.begin_array();
                let mut first = true;
                for item in values {
                    writer.element(&mut first);
                    item.encode(writer);
                }
                writer.end_array();
            }
            Self::Object(map) => map.encode(writer),
        }
    }

    fn encode_value(&self) -> Value {
        self.clone()
    }
}

impl Encode for Map<String, Value> {
    fn encode(&self, writer: &mut Writer) {
        writer.begin_object();
        let mut first = true;
        if let Some(entries) = self.as_small() {
            for (key, item) in entries {
                writer.key(&mut first, key);
                item.encode(writer);
            }
        } else {
            for (key, item) in self {
                writer.key(&mut first, key);
                item.encode(writer);
            }
        }
        writer.end_object();
    }

    fn encode_value(&self) -> Value {
        Value::Object(self.clone())
    }
}

impl Encode for Number {
    fn encode(&self, writer: &mut Writer) {
        writer.number(self);
    }

    fn encode_value(&self) -> Value {
        Value::Number(*self)
    }
}
