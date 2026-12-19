use std::cell::RefCell;
use std::fmt;

use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde::ser::{self as ser, SerializeMap, SerializeSeq};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::de::Decode;
use crate::number::Num;
use crate::read::Parser;
use crate::ser::{Encode, Writer};

pub fn serialize<T: Encode + ?Sized, S: Serializer>(
    value: &T,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let text = crate::encode_string(value);
    let mut parser = Parser::new(&text);
    replay(&mut parser, serializer)
}

fn replay<S: Serializer>(parser: &mut Parser<'_>, serializer: S) -> Result<S::Ok, S::Error> {
    let fail = |error: crate::Error| ser::Error::custom(error.message());
    match parser.peek() {
        Some(b'{') => {
            parser.enter().map_err(fail)?;
            let mut map = serializer.serialize_map(None)?;
            let cell = RefCell::new(parser);
            let mut first = true;
            // Bound: each pass reads one member of the text, which holds finitely many.
            loop {
                let key = cell.borrow_mut().next_key(&mut first).map_err(fail)?;
                let Some(key) = key else { break };
                cell.borrow_mut().colon().map_err(fail)?;
                map.serialize_key(&*key)?;
                map.serialize_value(&Replay(&cell))?;
            }
            cell.into_inner().end_object().map_err(fail)?;
            map.end()
        }
        Some(b'[') => {
            parser.enter().map_err(fail)?;
            let mut seq = serializer.serialize_seq(None)?;
            let cell = RefCell::new(parser);
            let mut first = true;
            // Bound: each pass reads one element of the text, which holds finitely many.
            while cell.borrow_mut().next_element(&mut first).map_err(fail)? {
                seq.serialize_element(&Replay(&cell))?;
            }
            cell.into_inner().end_array().map_err(fail)?;
            seq.end()
        }
        Some(b'"') => serializer.serialize_str(&parser.string().map_err(fail)?),
        Some(b'-' | b'0'..=b'9') => match parser.number().map_err(fail)? {
            Num::U64(value) => serializer.serialize_u64(value),
            Num::I64(value) => serializer.serialize_i64(value),
            Num::F64(value) => serializer.serialize_f64(value),
        },
        Some(b't' | b'f') => serializer.serialize_bool(bool::decode(parser).map_err(fail)?),
        _ => {
            parser.eat();
            parser.ident(b"ull").map_err(fail)?;
            serializer.serialize_unit()
        }
    }
}

struct Replay<'c, 'p, 'a>(&'c RefCell<&'p mut Parser<'a>>);

impl Serialize for Replay<'_, '_, '_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut parser = self.0.borrow_mut();
        replay(&mut parser, serializer)
    }
}

pub fn deserialize<'de, T: Decode, D: Deserializer<'de>>(deserializer: D) -> Result<T, D::Error> {
    let source = std::any::type_name::<D>();
    let content =
        source.contains("ContentDeserializer") || source.contains("ContentRefDeserializer");
    let value = source.contains("serde_json::value::Value") || source.contains("value::de::");
    if source.contains("serde_json::de::Deserializer<") {
        let raw = Box::<serde_json::value::RawValue>::deserialize(deserializer)?;
        let mut parser = Parser::new(raw.get());
        return T::decode(&mut parser)
            .and_then(|decoded| parser.finish().map(|()| decoded))
            .map_err(|error| de::Error::custom(error.message()));
    }
    let text = transcode(deserializer)?;
    if value && !content {
        let tree = crate::from_str::<crate::Value>(&text)
            .map_err(|error| de::Error::custom(error.message()))?;
        return crate::from_value(tree).map_err(|error| de::Error::custom(error.message()));
    }
    let mut parser = Parser::new(&text);
    parser.content = content;
    T::decode(&mut parser)
        .and_then(|decoded| parser.finish().map(|()| decoded))
        .map_err(|error| de::Error::custom(error.message()))
}

pub fn transcode<'de, D: Deserializer<'de>>(deserializer: D) -> Result<String, D::Error> {
    let mut writer = Writer::new();
    deserializer.deserialize_any(Transcode(&mut writer))?;
    Ok(writer.into_string())
}

struct Transcode<'w>(&'w mut Writer);

impl<'de> DeserializeSeed<'de> for Transcode<'_> {
    type Value = ();

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<(), D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for Transcode<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("any valid JSON value")
    }

    fn visit_bool<E: de::Error>(self, value: bool) -> Result<(), E> {
        self.0.bool(value);
        Ok(())
    }

    fn visit_i64<E: de::Error>(self, value: i64) -> Result<(), E> {
        self.0.i64(value);
        Ok(())
    }

    fn visit_u64<E: de::Error>(self, value: u64) -> Result<(), E> {
        self.0.u64(value);
        Ok(())
    }

    fn visit_f64<E: de::Error>(self, value: f64) -> Result<(), E> {
        self.0.f64(value);
        Ok(())
    }

    fn visit_str<E: de::Error>(self, value: &str) -> Result<(), E> {
        self.0.str(value);
        Ok(())
    }

    fn visit_unit<E: de::Error>(self) -> Result<(), E> {
        self.0.null();
        Ok(())
    }

    fn visit_none<E: de::Error>(self) -> Result<(), E> {
        self.0.null();
        Ok(())
    }

    fn visit_some<D: Deserializer<'de>>(self, deserializer: D) -> Result<(), D::Error> {
        deserializer.deserialize_any(self)
    }

    fn visit_newtype_struct<D: Deserializer<'de>>(self, deserializer: D) -> Result<(), D::Error> {
        deserializer.deserialize_any(self)
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<(), A::Error> {
        self.0.begin_array();
        let mut first = true;
        // Bound: each pass takes one element from serde's access, which ends with its input.
        loop {
            let mark = self.0.len();
            self.0.element(&mut first);
            if seq.next_element_seed(Transcode(&mut *self.0))?.is_none() {
                self.0.truncate(mark);
                break;
            }
        }
        self.0.end_array();
        Ok(())
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<(), A::Error> {
        self.0.begin_object();
        let mut first = true;
        // Bound: each pass takes one entry from serde's access, which ends with its input.
        while map
            .next_key_seed(Key {
                writer: &mut *self.0,
                first: &mut first,
            })?
            .is_some()
        {
            map.next_value_seed(Transcode(&mut *self.0))?;
        }
        self.0.end_object();
        Ok(())
    }
}

struct Key<'w> {
    writer: &'w mut Writer,
    first: &'w mut bool,
}

impl<'de> DeserializeSeed<'de> for Key<'_> {
    type Value = ();

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<(), D::Error> {
        deserializer.deserialize_str(self)
    }
}

impl Visitor<'_> for Key<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a string")
    }

    fn visit_str<E: de::Error>(self, key: &str) -> Result<(), E> {
        self.writer.key(self.first, key);
        Ok(())
    }
}

impl Serialize for crate::Value {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serialize(self, serializer)
    }
}

impl<'de> Deserialize<'de> for crate::Value {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = transcode(deserializer)?;
        crate::from_str(&text).map_err(|error| de::Error::custom(error.message()))
    }
}

impl Serialize for crate::CanonicalJson {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serialize(self, serializer)
    }
}

impl<'de> Deserialize<'de> for crate::CanonicalJson {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        crate::Value::deserialize(deserializer).map(|value| Self::of(&value))
    }
}

crate::serde_bridge!(crate::RawValue);

#[macro_export]
macro_rules! serde_bridge {
    ($($ty:ty),* $(,)?) => {$(
        impl ::serde::Serialize for $ty {
            fn serialize<S: ::serde::Serializer>(&self, serializer: S) -> ::core::result::Result<S::Ok, S::Error> {
                $crate::bridge::serialize(self, serializer)
            }
        }

        impl<'de> ::serde::Deserialize<'de> for $ty {
            fn deserialize<D: ::serde::Deserializer<'de>>(deserializer: D) -> ::core::result::Result<Self, D::Error> {
                $crate::bridge::deserialize(deserializer)
            }
        }
    )*};
}

#[must_use]
pub fn to_serde_value(value: crate::Value) -> serde_json::Value {
    match value {
        crate::Value::Null => serde_json::Value::Null,
        crate::Value::Bool(value) => serde_json::Value::Bool(value),
        crate::Value::Number(number) => match number.num() {
            Num::U64(value) => serde_json::Value::from(value),
            Num::I64(value) => serde_json::Value::from(value),
            Num::F64(value) => serde_json::Value::from(value),
        },
        crate::Value::String(text) => serde_json::Value::String(text),
        crate::Value::Array(values) => {
            serde_json::Value::Array(values.into_iter().map(to_serde_value).collect())
        }
        crate::Value::Object(map) => serde_json::Value::Object(
            map.into_iter()
                .map(|(key, value)| (key, to_serde_value(value)))
                .collect(),
        ),
    }
}

#[must_use]
pub fn from_serde_value(value: serde_json::Value) -> crate::Value {
    match value {
        serde_json::Value::Null => crate::Value::Null,
        serde_json::Value::Bool(value) => crate::Value::Bool(value),
        serde_json::Value::Number(number) => {
            if let Some(value) = number.as_u64() {
                crate::Value::from(value)
            } else if let Some(value) = number.as_i64() {
                crate::Value::from(value)
            } else {
                crate::Value::from(number.as_f64().unwrap_or_default())
            }
        }
        serde_json::Value::String(text) => crate::Value::String(text),
        serde_json::Value::Array(values) => {
            crate::Value::Array(values.into_iter().map(from_serde_value).collect())
        }
        serde_json::Value::Object(map) => crate::Value::Object(
            map.into_iter()
                .map(|(key, value)| (key, from_serde_value(value)))
                .collect(),
        ),
    }
}

impl Decode for serde_json::Value {
    fn decode(parser: &mut Parser<'_>) -> crate::Result<Self> {
        crate::value::decode_value(parser).map(to_serde_value)
    }
}

impl Encode for serde_json::Value {
    fn encode(&self, writer: &mut Writer) {
        match self {
            Self::Null => writer.null(),
            Self::Bool(value) => writer.bool(*value),
            Self::Number(number) => writer.raw(&number.to_string()),
            Self::String(text) => writer.str(text),
            Self::Array(values) => values.encode(writer),
            Self::Object(map) => map.encode(writer),
        }
    }
}

impl Decode for serde_json::Map<String, serde_json::Value> {
    fn decode(parser: &mut Parser<'_>) -> crate::Result<Self> {
        let mut out = Self::new();
        crate::de::decode_map(parser, &mut |parser, key| {
            out.insert(key, serde_json::Value::decode(parser)?);
            Ok(())
        })?;
        Ok(out)
    }
}

impl Encode for serde_json::Map<String, serde_json::Value> {
    fn encode(&self, writer: &mut Writer) {
        writer.begin_object();
        let mut first = true;
        for (key, value) in self {
            writer.key(&mut first, key);
            value.encode(writer);
        }
        writer.end_object();
    }
}

impl Decode for Box<serde_json::value::RawValue> {
    fn decode(parser: &mut Parser<'_>) -> crate::Result<Self> {
        let text = crate::de::decode_raw(parser)?;
        serde_json::value::RawValue::from_string(text.into_owned()).map_err(crate::Error::custom)
    }
}

impl Encode for serde_json::value::RawValue {
    fn encode(&self, writer: &mut Writer) {
        writer.raw(self.get());
    }
}

pub fn decode_serde<T: Decode>(value: &serde_json::Value) -> crate::Result<T> {
    crate::from_value(from_serde_value(value.clone()))
}

#[must_use]
pub fn encode_serde<T: Encode + ?Sized>(value: &T) -> serde_json::Value {
    to_serde_value(crate::encode_value(value))
}

impl Serialize for crate::Map<String, crate::Value> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serialize(self, serializer)
    }
}

impl<'de> Deserialize<'de> for crate::Map<String, crate::Value> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let mut writer = Writer::new();
        deserializer.deserialize_map(ObjectTranscode(&mut writer))?;
        crate::from_str(&writer.into_string()).map_err(|error| de::Error::custom(error.message()))
    }
}

struct ObjectTranscode<'w>(&'w mut Writer);

impl<'de> Visitor<'de> for ObjectTranscode<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a map")
    }

    fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<(), A::Error> {
        Transcode(self.0).visit_map(map)
    }
}

impl Serialize for crate::Number {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serialize(self, serializer)
    }
}

impl<'de> Deserialize<'de> for crate::Number {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = transcode(deserializer)?;
        crate::from_str(&text).map_err(|error| de::Error::custom(error.message()))
    }
}

impl<'de> Deserialize<'de> for crate::de::IgnoredAny {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        de::IgnoredAny::deserialize(deserializer).map(|_| Self)
    }
}
