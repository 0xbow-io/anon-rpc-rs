#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

use std::borrow::Cow;

pub mod bounded;
#[cfg(feature = "serde-reference")]
#[doc(hidden)]
pub mod bridge;
mod canonical_json;
pub mod de;
pub mod error;
mod impls;
mod macros;
pub mod map;
mod number;
pub mod raw;
mod read;
mod scan;
pub mod ser;
mod sorted;
mod stack;
mod tree;
pub mod value;
#[cfg(feature = "serde-reference")]
#[doc(hidden)]
pub mod via_serde;
pub mod walk;

pub use canonical_json::CanonicalJson;
pub use de::Decode;
pub use error::{Category, Error, Unexpected};
pub use impls::MapKey;
pub use map::{CollectObject, Map};
pub use number::Number;
pub use raw::{RawMembers, RawSpan, RawValue, to_raw_value};
pub use read::Parser;
pub use ser::{Encode, Writer};
pub use sorted::encode_sorted;
pub use value::{Index, Value};

pub type Result<T, E = Error> = std::result::Result<T, E>;

#[doc(hidden)]
pub mod __private {
    #[cfg(feature = "serde-reference")]
    pub use serde;
    pub use std::vec;

    pub fn value_of<T: crate::Encode + ?Sized>(value: &T) -> crate::Value {
        crate::encode_value(value)
    }
}

#[inline]
pub fn from_str<T: Decode>(src: &str) -> Result<T> {
    if let Some(decoded) = T::decode_text_whole(src) {
        return Ok(decoded);
    }
    parse_str(src)
}

#[inline(never)]
fn parse_str<T: Decode>(src: &str) -> Result<T> {
    let mut parser = Parser::new(src);
    let decoded = decode_whole(&mut parser);
    parser.release();
    match decoded {
        Ok(value) => Ok(value),
        Err(error) => Err(error.locate(src.as_bytes())),
    }
}

#[inline]
fn decode_whole<T: Decode>(parser: &mut Parser<'_>) -> Result<T> {
    let value = T::decode(parser)?;
    parser.finish()?;
    Ok(value)
}

pub fn from_str_raw_fields<'a>(
    src: &'a str,
    shape: &de::StructShape,
    fields: &mut [Option<Cow<'a, str>>],
) -> Result<()> {
    let mut parser = Parser::new(src);
    de::decode_struct(&mut parser, shape, &mut |parser, index| {
        let raw = parser.raw_value()?;
        if let Some(slot) = fields.get_mut(index) {
            *slot = Some(raw);
        }
        Ok(())
    })
    .and_then(|()| parser.finish())
    .map_err(|error| error.locate(src.as_bytes()))
}

pub fn from_str_with_ignored<T: Decode>(src: &str) -> Result<(T, Option<String>)> {
    let mut parser = Parser::new(src);
    parser.track_ignored();
    let value = T::decode(&mut parser)
        .and_then(|value| parser.finish().map(|()| value))
        .map_err(|error| error.locate(src.as_bytes()))?;
    Ok((value, parser.last_ignored()))
}

pub fn from_value_with_ignored<T: Decode>(value: &Value) -> Result<(T, Option<String>)> {
    let mut parser = Parser::from_value(value.clone());
    parser.track_ignored();
    let decoded = T::decode(&mut parser).map_err(Error::without_offset)?;
    Ok((decoded, parser.last_ignored()))
}

pub fn from_slice<T: Decode>(bytes: &[u8]) -> Result<T> {
    match std::str::from_utf8(bytes) {
        Ok(text) => from_str(text),
        Err(invalid) => Err(Error::syntax(
            error::Syntax::InvalidUnicodeCodePoint,
            invalid.valid_up_to() + 1,
        )
        .locate(bytes)),
    }
}

pub fn from_str_as_value<T: Decode>(src: &str) -> Result<T> {
    match from_str(src) {
        Ok(decoded) => Ok(decoded),
        Err(_) => from_value(from_str::<Value>(src)?),
    }
}

pub fn from_reader<R: std::io::Read, T: Decode>(mut reader: R) -> Result<T> {
    let mut bytes = Vec::new();
    reader.read_to_end(&mut bytes).map_err(Error::io)?;
    from_slice(&bytes)
}

#[inline]
pub fn from_value<T: Decode>(value: Value) -> Result<T> {
    let value = match T::decode_value_whole(value) {
        Ok(decoded) => return decoded.map_err(Error::without_offset),
        Err(value) => value,
    };
    let mut parser = Parser::from_value(value);
    let decoded = T::decode(&mut parser);
    parser.release();
    decoded.map_err(Error::without_offset)
}

#[inline]
pub fn from_value_ref<T: Decode>(value: &Value) -> Result<T> {
    let mut parser = Parser::from_value_ref(value);
    let decoded = T::decode(&mut parser);
    parser.release();
    decoded.map_err(Error::without_offset)
}

#[must_use]
pub fn encode_string<T: Encode + ?Sized>(value: &T) -> String {
    let mut writer = Writer::new();
    value.encode(&mut writer);
    writer.into_string()
}

#[must_use]
pub fn encode_string_with_capacity<T: Encode + ?Sized>(value: &T, capacity: usize) -> String {
    let mut writer = Writer::with_capacity(capacity);
    value.encode(&mut writer);
    let mut text = writer.into_string();
    if text.capacity() != text.len() {
        text.shrink_to_fit();
    }
    text
}

#[must_use]
pub fn encode_value<T: Encode + ?Sized>(value: &T) -> Value {
    value.encode_value()
}

fn value_from_text<T: Encode + ?Sized>(value: &T) -> Value {
    let mut writer = Writer::recording();
    value.encode(&mut writer);
    writer.into_value()
}

#[doc(hidden)]
#[must_use]
pub fn encoded_with(write: impl FnOnce(&mut Writer)) -> Value {
    let mut writer = Writer::recording();
    write(&mut writer);
    writer.into_value()
}

pub fn to_string<T: Encode + ?Sized>(value: &T) -> Result<String> {
    Ok(encode_string(value))
}

pub fn to_string_pretty<T: Encode + ?Sized>(value: &T) -> Result<String> {
    Ok(ser::pretty(&encode_string(value)))
}

pub fn to_vec<T: Encode + ?Sized>(value: &T) -> Result<Vec<u8>> {
    Ok(encode_string(value).into_bytes())
}

pub fn to_vec_pretty<T: Encode + ?Sized>(value: &T) -> Result<Vec<u8>> {
    Ok(ser::pretty(&encode_string(value)).into_bytes())
}

pub fn to_writer<W: std::io::Write, T: Encode + ?Sized>(mut writer: W, value: &T) -> Result<()> {
    writer
        .write_all(encode_string(value).as_bytes())
        .map_err(Error::io)
}

pub fn to_writer_pretty<W: std::io::Write, T: Encode + ?Sized>(
    mut writer: W,
    value: &T,
) -> Result<()> {
    writer
        .write_all(ser::pretty(&encode_string(value)).as_bytes())
        .map_err(Error::io)
}

pub fn to_value<T: Encode>(value: T) -> Result<Value> {
    Ok(encode_value(&value))
}

pub fn check(src: &str) -> Result<()> {
    let mut parser = Parser::new(src);
    parser
        .check_value()
        .and_then(|()| parser.finish())
        .map_err(|error| error.locate(src.as_bytes()))
}

#[cfg(feature = "serde-reference")]
#[macro_export]
#[doc(hidden)]
macro_rules! __serde_bridge {
    (encode [$($generics:tt)*] [$($ty:tt)*] [$($where:tt)*]) => {
        #[automatically_derived]
        impl<$($generics)*> $crate::__private::serde::Serialize for $($ty)* $($where)* {
            fn serialize<S: $crate::__private::serde::Serializer>(
                &self,
                serializer: S,
            ) -> ::core::result::Result<S::Ok, S::Error> {
                $crate::bridge::serialize(self, serializer)
            }
        }
    };
    (decode [$($generics:tt)*] [$($ty:tt)*] [$($where:tt)*]) => {
        #[automatically_derived]
        impl<'de, $($generics)*> $crate::__private::serde::Deserialize<'de> for $($ty)* $($where)* {
            fn deserialize<D: $crate::__private::serde::Deserializer<'de>>(
                deserializer: D,
            ) -> ::core::result::Result<Self, D::Error> {
                $crate::bridge::deserialize(deserializer)
            }
        }
    };
}

#[cfg(not(feature = "serde-reference"))]
#[macro_export]
#[doc(hidden)]
macro_rules! __serde_bridge {
    ($($tokens:tt)*) => {};
}
