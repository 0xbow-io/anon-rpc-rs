use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

use crate::de::{self, Decode};
use crate::error::{Error, Result, Unexpected};
use crate::read::Parser;
use crate::ser::{Encode, Writer};
use crate::value::Value;

impl Decode for String {
    #[inline]
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        if let Some(held) = parser.tree()
            && let Some(text) = held.take_if_string()
        {
            return Ok(text);
        }
        de::decode_string(parser)
    }
}

impl Encode for String {
    #[inline]
    fn encode(&self, writer: &mut Writer) {
        writer.str(self);
    }

    fn encode_value(&self) -> Value {
        Value::String(self.clone())
    }
}

impl Encode for str {
    #[inline]
    fn encode(&self, writer: &mut Writer) {
        writer.str(self);
    }

    fn encode_value(&self) -> Value {
        Value::String(self.to_owned())
    }
}

impl Decode for Box<str> {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        de::decode_string(parser).map(String::into_boxed_str)
    }
}

impl<T: ?Sized + ToOwned> Decode for Cow<'_, T>
where
    T::Owned: Decode,
{
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        T::Owned::decode(parser).map(Cow::Owned)
    }
}

impl<T: ?Sized + ToOwned + Encode> Encode for Cow<'_, T> {
    fn encode(&self, writer: &mut Writer) {
        T::encode(self, writer);
    }

    fn encode_value(&self) -> Value {
        T::encode_value(self)
    }
}

impl Decode for char {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        let text = de::decode_str(parser, "a character")?;
        let mut chars = text.chars();
        match (chars.next(), chars.next()) {
            (Some(only), None) => Ok(only),
            _ => Err(parser.fix(Error::invalid_value(Unexpected::Str(&text), "a character"))),
        }
    }
}

impl Encode for char {
    fn encode(&self, writer: &mut Writer) {
        writer.str(self.encode_utf8(&mut [0_u8; 4]));
    }
}

impl Decode for bool {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        if let Some(value) = parser.tree().and_then(crate::tree::Tree::take_if_bool) {
            return Ok(value);
        }
        let value = match parser.peek() {
            Some(b't') => true,
            Some(b'f') => false,
            Some(_) => return Err(parser.invalid_type("a boolean")),
            None => return Err(parser.eof_value()),
        };
        parser.eat();
        parser.ident(if value { b"rue" } else { b"alse" })?;
        Ok(value)
    }
}

impl Encode for bool {
    fn encode(&self, writer: &mut Writer) {
        writer.bool(*self);
    }

    fn encode_value(&self) -> Value {
        Value::Bool(*self)
    }
}

impl Decode for () {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        match parser.peek() {
            Some(b'n') => {
                parser.eat();
                parser.ident(b"ull")
            }
            Some(_) => Err(parser.invalid_type("unit")),
            None => Err(parser.eof_value()),
        }
    }
}

impl Encode for () {
    fn encode(&self, writer: &mut Writer) {
        writer.null();
    }

    fn encode_value(&self) -> Value {
        Value::Null
    }
}

macro_rules! unsigned {
    ($($ty:ident),*) => {$(
        impl Decode for $ty {
            #[inline]
            fn decode(parser: &mut Parser<'_>) -> Result<Self> {
                let max = u64::try_from($ty::MAX).unwrap_or(u64::MAX);
                let value = de::decode_unsigned(parser, max, stringify!($ty))?;
                match Self::try_from(value) {
                    Ok(value) => Ok(value),
                    Err(_) => Err(Error::custom("integer out of range")),
                }
            }
        }

        impl Encode for $ty {
            #[inline]
            fn encode(&self, writer: &mut Writer) {
                writer.u64(u64::try_from(*self).unwrap_or(u64::MAX));
            }

            fn encode_value(&self) -> Value {
                Value::Number(crate::Number::from(u64::try_from(*self).unwrap_or(u64::MAX)))
            }
        }
    )*};
}

unsigned!(u8, u16, u32, u64, usize);

macro_rules! signed {
    ($($ty:ident),*) => {$(
        impl Decode for $ty {
            #[inline]
            fn decode(parser: &mut Parser<'_>) -> Result<Self> {
                let min = i64::try_from($ty::MIN).unwrap_or(i64::MIN);
                let max = i64::try_from($ty::MAX).unwrap_or(i64::MAX);
                let value = de::decode_signed(parser, min, max, stringify!($ty))?;
                Self::try_from(value).map_err(|_| Error::custom("integer out of range"))
            }
        }

        impl Encode for $ty {
            #[inline]
            fn encode(&self, writer: &mut Writer) {
                writer.i64(i64::try_from(*self).unwrap_or(i64::MAX));
            }

            fn encode_value(&self) -> Value {
                Value::Number(crate::Number::from(i64::try_from(*self).unwrap_or(i64::MAX)))
            }
        }
    )*};
}

signed!(i8, i16, i32, i64, isize);

impl Decode for u128 {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        if parser.is_value() {
            return de::decode_unsigned(parser, u64::MAX, "u128").map(Self::from);
        }
        parser.integer128(false)
    }
}

impl Decode for i128 {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        if parser.is_value() {
            return if parser.peek() == Some(b'-') {
                de::decode_signed(parser, i64::MIN, i64::MAX, "i128").map(Self::from)
            } else {
                de::decode_unsigned(parser, u64::MAX, "i128").map(Self::from)
            };
        }
        parser.integer128(true)
    }
}

impl Encode for u128 {
    fn encode(&self, writer: &mut Writer) {
        writer.raw(&self.to_string());
    }
}

impl Encode for i128 {
    fn encode(&self, writer: &mut Writer) {
        writer.raw(&self.to_string());
    }
}

impl Decode for std::path::PathBuf {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        de::decode_str(parser, "path string").map(|path| Self::from(&*path))
    }
}

impl Encode for std::path::Path {
    fn encode(&self, writer: &mut Writer) {
        writer.str(&self.to_string_lossy());
    }
}

impl Encode for std::path::PathBuf {
    fn encode(&self, writer: &mut Writer) {
        self.as_path().encode(writer);
    }
}

macro_rules! nonzero {
    ($($ty:ident: $primitive:ident),*) => {$(
        impl Decode for std::num::$ty {
            fn decode(parser: &mut Parser<'_>) -> Result<Self> {
                const EXPECTED: &str = concat!("a nonzero ", stringify!($primitive));
                let value = nonzero!(@read $primitive, parser, EXPECTED)?;
                Self::new(value).ok_or_else(|| {
                    parser.fix(Error::invalid_value(Unexpected::Unsigned(0), EXPECTED))
                })
            }
        }

        impl Encode for std::num::$ty {
            fn encode(&self, writer: &mut Writer) {
                self.get().encode(writer);
            }
        }
    )*};
    (@read u8, $parser:ident, $expected:ident) => { nonzero!(@unsigned u8, $parser, $expected) };
    (@read u16, $parser:ident, $expected:ident) => { nonzero!(@unsigned u16, $parser, $expected) };
    (@read u32, $parser:ident, $expected:ident) => { nonzero!(@unsigned u32, $parser, $expected) };
    (@read u64, $parser:ident, $expected:ident) => { nonzero!(@unsigned u64, $parser, $expected) };
    (@read usize, $parser:ident, $expected:ident) => { nonzero!(@unsigned usize, $parser, $expected) };
    (@read $primitive:ident, $parser:ident, $expected:ident) => {{
        let min = i64::try_from($primitive::MIN).unwrap_or(i64::MIN);
        let max = i64::try_from($primitive::MAX).unwrap_or(i64::MAX);
        de::decode_signed($parser, min, max, $expected).and_then(|value| {
            $primitive::try_from(value).map_err(|_| Error::custom("integer out of range"))
        })
    }};
    (@unsigned $primitive:ident, $parser:ident, $expected:ident) => {{
        let max = u64::try_from($primitive::MAX).unwrap_or(u64::MAX);
        de::decode_unsigned($parser, max, $expected).and_then(|value| {
            $primitive::try_from(value).map_err(|_| Error::custom("integer out of range"))
        })
    }};
}

nonzero!(
    NonZeroU8: u8, NonZeroU16: u16, NonZeroU32: u32, NonZeroU64: u64, NonZeroUsize: usize,
    NonZeroI8: i8, NonZeroI16: i16, NonZeroI32: i32, NonZeroI64: i64, NonZeroIsize: isize
);

impl Decode for f64 {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        de::decode_float(parser, "f64")
    }
}

impl Encode for f64 {
    fn encode(&self, writer: &mut Writer) {
        writer.f64(*self);
    }

    fn encode_value(&self) -> Value {
        crate::Number::from_f64(*self).map_or(Value::Null, Value::Number)
    }
}

impl Decode for f32 {
    #[expect(
        clippy::cast_possible_truncation,
        reason = "serde's f32 visitor narrows the f64 it reads"
    )]
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        de::decode_float(parser, "f32").map(|value| value as Self)
    }
}

impl Encode for f32 {
    fn encode(&self, writer: &mut Writer) {
        writer.f32(*self);
    }
}

impl<T: Decode> Decode for Option<T> {
    const FIELDS: Option<&'static [&'static str]> = T::FIELDS;

    fn decode_flattened(parser: &mut Parser<'_>) -> Result<Self> {
        Ok(T::decode(parser).ok())
    }

    #[inline]
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        match parser.tree() {
            Some(held) => {
                if held.take_if_null() {
                    return Ok(None);
                }
            }
            None => {
                if parser.text_peek() == Some(b'n') {
                    parser.text_eat();
                    parser.text_ident(b"ull")?;
                    return Ok(None);
                }
            }
        }
        parser.enter_wrapped();
        let value = T::decode(parser)?;
        parser.step_out();
        Ok(Some(value))
    }

    fn absent(_: &'static str) -> Result<Self> {
        Ok(None)
    }
}

impl<T: Encode> Encode for Option<T> {
    #[inline]
    fn encode(&self, writer: &mut Writer) {
        match self {
            Some(value) => value.encode(writer),
            None => writer.null(),
        }
    }

    fn encode_value(&self) -> Value {
        self.as_ref().map_or(Value::Null, T::encode_value)
    }
}

impl<T: Decode> Decode for Box<T> {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        T::decode(parser).map(Box::new)
    }

    fn absent(field: &'static str) -> Result<Self> {
        T::absent(field).map(Box::new)
    }
}

impl<T: Decode> Decode for Arc<T> {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        T::decode(parser).map(Self::new)
    }

    fn absent(field: &'static str) -> Result<Self> {
        T::absent(field).map(Self::new)
    }
}

impl<T: Decode> Decode for Rc<T> {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        T::decode(parser).map(Self::new)
    }
}

impl<T: Encode + ?Sized> Encode for Box<T> {
    fn encode(&self, writer: &mut Writer) {
        (**self).encode(writer);
    }

    fn encode_value(&self) -> Value {
        (**self).encode_value()
    }
}

impl<T: Encode + ?Sized> Encode for Arc<T> {
    fn encode(&self, writer: &mut Writer) {
        (**self).encode(writer);
    }

    fn encode_value(&self) -> Value {
        (**self).encode_value()
    }
}

impl<T: Encode + ?Sized> Encode for Rc<T> {
    fn encode(&self, writer: &mut Writer) {
        (**self).encode(writer);
    }

    fn encode_value(&self) -> Value {
        (**self).encode_value()
    }
}

impl<T: Encode + ?Sized> Encode for &T {
    #[inline]
    fn encode(&self, writer: &mut Writer) {
        (**self).encode(writer);
    }

    fn encode_value(&self) -> Value {
        (**self).encode_value()
    }
}

impl<T: Encode + ?Sized> Encode for &mut T {
    fn encode(&self, writer: &mut Writer) {
        (**self).encode(writer);
    }

    fn encode_value(&self) -> Value {
        (**self).encode_value()
    }
}

const SEQ_RESERVE_BYTES: usize = 1 << 20;

struct Pushed<T>(Vec<T>);

impl<'a, T: Decode> de::Elements<'a> for Pushed<T> {
    #[inline]
    fn element(&mut self, parser: &mut Parser<'a>, _: usize) -> Result<()> {
        self.0.push(T::decode(parser)?);
        Ok(())
    }
}

impl<T: Decode> Decode for Vec<T> {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        let len = match parser.tree_ref() {
            Some(held) => held.array_len().unwrap_or(0),
            None => 0,
        };
        let mut out = Pushed(crate::bounded::vec_up_to(
            len,
            SEQ_RESERVE_BYTES / size_of::<T>().max(1),
        ));
        let read = de::decode_elements_into(parser, &mut out);
        match read {
            Ok(()) => Ok(out.0),
            Err(error) => Err(error),
        }
    }
}

impl<T: Encode> Encode for Vec<T> {
    #[inline]
    fn encode(&self, writer: &mut Writer) {
        self.as_slice().encode(writer);
    }

    fn encode_value(&self) -> Value {
        self.as_slice().encode_value()
    }
}

impl<T: Encode> Encode for [T] {
    fn encode(&self, writer: &mut Writer) {
        writer.begin_array();
        let mut first = true;
        for element in self {
            writer.element(&mut first);
            element.encode(writer);
        }
        writer.end_array();
    }

    fn encode_value(&self) -> Value {
        Value::Array(self.iter().map(T::encode_value).collect())
    }
}

impl<T: Encode, const N: usize> Encode for [T; N] {
    fn encode(&self, writer: &mut Writer) {
        self.as_slice().encode(writer);
    }

    fn encode_value(&self) -> Value {
        self.as_slice().encode_value()
    }
}

impl<T: Decode, const N: usize> Decode for [T; N] {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        let mut items = Pushed(crate::bounded::vec_up_to(N, N));
        let read = de::decode_array(parser, N, &mut items);
        match read {
            Ok(()) => array_of(items.0),
            Err(error) => Err(error),
        }
    }
}

fn array_of<T, const N: usize>(items: Vec<T>) -> Result<[T; N]> {
    assert_eq!(
        items.len(),
        N,
        "decode_array reads exactly N elements or fails"
    );
    match <[T; N]>::try_from(items) {
        Ok(array) => Ok(array),
        Err(items) => Err(Error::invalid_length(
            items.len(),
            &format!("an array of length {N}"),
        )),
    }
}

impl<T: Decode + Ord> Decode for BTreeSet<T> {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        let mut out = Self::new();
        de::decode_seq(parser, &mut |parser| {
            out.insert(T::decode(parser)?);
            Ok(())
        })?;
        Ok(out)
    }
}

impl<T: Encode> Encode for BTreeSet<T> {
    fn encode(&self, writer: &mut Writer) {
        writer.begin_array();
        let mut first = true;
        for element in self {
            writer.element(&mut first);
            element.encode(writer);
        }
        writer.end_array();
    }
}

pub trait MapKey: Sized {
    fn from_key(key: String) -> Result<Self>;

    fn from_key_text(key: Cow<'_, str>) -> Result<Self> {
        Self::from_key(key.into_owned())
    }

    fn key_text(&self) -> Cow<'_, str>;
}

impl MapKey for String {
    fn from_key(key: String) -> Result<Self> {
        Ok(key)
    }

    fn key_text(&self) -> Cow<'_, str> {
        Cow::Borrowed(self)
    }
}

impl<K: MapKey + Ord, V: Decode> Decode for BTreeMap<K, V> {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        let mut out = Self::new();
        de::decode_map_keyed(parser, &mut |parser, key: K| {
            if out.contains_key(&key) {
                return Err(Error::duplicate_field(&key.key_text()));
            }
            out.insert(key, V::decode(parser)?);
            Ok(())
        })?;
        Ok(out)
    }
}

impl<K: MapKey, V: Encode> Encode for BTreeMap<K, V> {
    fn encode(&self, writer: &mut Writer) {
        writer.begin_object();
        let mut first = true;
        for (key, value) in self {
            writer.key(&mut first, &key.key_text());
            value.encode(writer);
        }
        writer.end_object();
    }

    fn encode_value(&self) -> Value {
        Value::Object(
            self.iter()
                .map(|(key, value)| (key.key_text().into_owned(), value.encode_value()))
                .collect(),
        )
    }
}

mod pair {
    use super::{Decode, Encode, Error, Parser, Result, Writer, de};

    impl<A: Encode, B: Encode> Encode for (A, B) {
        fn encode(&self, writer: &mut Writer) {
            writer.begin_array();
            self.0.encode(writer);
            writer.raw(",");
            self.1.encode(writer);
            writer.end_array();
        }
    }

    impl<A: Decode, B: Decode> Decode for (A, B) {
        fn decode(parser: &mut Parser<'_>) -> Result<Self> {
            let mut first = None;
            let mut second = None;
            let expecting = "a tuple of size 2";
            de::decode_tuple(parser, expecting, expecting, 2, &mut |parser, index| {
                if index == 0 {
                    first = Some(A::decode(parser)?);
                } else {
                    second = Some(B::decode(parser)?);
                }
                Ok(())
            })?;
            assert!(
                first.is_some() && second.is_some(),
                "decode_tuple reads exactly two elements or fails"
            );
            match (first, second) {
                (Some(first), Some(second)) => Ok((first, second)),
                _ => Err(Error::invalid_length(0, expecting)),
            }
        }
    }
}
