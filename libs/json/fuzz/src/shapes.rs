use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::counts::Counts;

mod derived;

#[derive(Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Strict {
    pub a: Option<u64>,
    #[serde(default)]
    pub b: Vec<bool>,
    pub k: Option<String>,
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
pub struct Loose {
    pub a: u64,
    #[serde(alias = "")]
    pub b: Option<Strict>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub k: Option<bool>,
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Generic<T> {
    pub a: T,
    #[serde(default)]
    pub b: Option<T>,
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
pub struct Inner {
    #[serde(default)]
    pub b: Option<bool>,
    #[serde(default)]
    pub k: Option<String>,
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
pub struct Flat {
    pub a: Option<u64>,
    #[serde(flatten)]
    pub rest: Inner,
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
#[serde(tag = "k")]
pub enum Tagged {
    #[serde(rename = "a")]
    A { b: Option<u64> },
    #[serde(rename = "b")]
    B(Generic<bool>),
    #[serde(rename = "")]
    Empty,
    #[serde(rename = "k")]
    K(Any),
}

fn to_codec(value: serde_json::Value) -> json::Value {
    match value {
        serde_json::Value::Null => json::Value::Null,
        serde_json::Value::Bool(value) => json::Value::Bool(value),
        serde_json::Value::Number(number) => match (number.as_u64(), number.as_i64()) {
            (Some(value), _) => json::Value::from(value),
            (None, Some(value)) => json::Value::from(value),
            (None, None) => json::Value::from(number.as_f64().expect("a finite float")),
        },
        serde_json::Value::String(value) => json::Value::String(value),
        serde_json::Value::Array(values) => {
            json::Value::Array(values.into_iter().map(to_codec).collect())
        }
        serde_json::Value::Object(map) => json::Value::Object(to_codec_map(map)),
    }
}

fn to_codec_map(map: serde_json::Map<String, serde_json::Value>) -> json::Map<String, json::Value> {
    map.into_iter()
        .map(|(key, value)| (key, to_codec(value)))
        .collect()
}

fn to_serde(value: &json::Value) -> serde_json::Value {
    match value {
        json::Value::Null => serde_json::Value::Null,
        json::Value::Bool(value) => serde_json::Value::Bool(*value),
        json::Value::Number(number) => match (number.as_u64(), number.as_i64()) {
            (Some(value), _) => serde_json::Value::from(value),
            (None, Some(value)) => serde_json::Value::from(value),
            (None, None) => serde_json::Value::from(number.as_f64().expect("a float")),
        },
        json::Value::String(value) => serde_json::Value::String(value.clone()),
        json::Value::Array(values) => {
            serde_json::Value::Array(values.iter().map(to_serde).collect())
        }
        json::Value::Object(map) => serde_json::Value::Object(
            map.iter()
                .map(|(key, value)| (key.clone(), to_serde(value)))
                .collect(),
        ),
    }
}

#[derive(Debug, PartialEq)]
pub struct Any(json::Value);

impl<'de> Deserialize<'de> for Any {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        serde_json::Value::deserialize(deserializer).map(|value| Self(to_codec(value)))
    }
}

impl Serialize for Any {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        to_serde(&self.0).serialize(serializer)
    }
}

impl json::Decode for Any {
    fn decode(parser: &mut json::Parser<'_>) -> json::Result<Self> {
        json::Value::decode(parser).map(Self)
    }
}

impl json::Encode for Any {
    fn encode(&self, writer: &mut json::Writer) {
        self.0.encode(writer);
    }

    fn encode_value(&self) -> json::Value {
        self.0.clone()
    }
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
pub struct Long {
    #[serde(rename = "abcdefgh1")]
    pub first: Option<u64>,
    #[serde(rename = "abcdefgh2")]
    pub second: Option<u64>,
    #[serde(rename = "ab")]
    pub short: Option<u64>,
    #[serde(rename = "k")]
    pub nested: Option<Inner>,
    #[serde(rename = "abcdefghijklmnop1")]
    pub longest: Option<u64>,
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
#[serde(tag = "")]
pub enum Tagged2 {
    #[serde(rename = "b")]
    B(BTreeMap<String, bool>),
    #[serde(rename = "k")]
    K(FlatDeny),
    #[serde(rename = "a")]
    E(Obj),
    #[serde(rename = "x")]
    X {
        k: Option<Unit>,
        b: Option<External>,
    },
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct FlatDeny {
    pub a: Option<u64>,
    #[serde(flatten)]
    pub rest: Inner,
}

#[derive(Debug, PartialEq)]
pub struct Obj(json::Map<String, json::Value>);

impl<'de> Deserialize<'de> for Obj {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let map = serde_json::Map::<String, serde_json::Value>::deserialize(deserializer)?;
        Ok(Self(to_codec_map(map)))
    }
}

impl Serialize for Obj {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_map(self.0.iter().map(|(key, value)| (key, to_serde(value))))
    }
}

impl json::Decode for Obj {
    fn decode(parser: &mut json::Parser<'_>) -> json::Result<Self> {
        json::Map::decode(parser).map(Self)
    }
}

impl json::Encode for Obj {
    fn encode(&self, writer: &mut json::Writer) {
        self.0.encode(writer);
    }

    fn encode_value(&self) -> json::Value {
        json::Value::Object(self.0.clone())
    }
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
pub struct FlatTagged {
    pub a: Option<u64>,
    #[serde(flatten)]
    pub tagged: Tagged,
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
#[serde(tag = "k", content = "a", deny_unknown_fields)]
pub enum Adjacent {
    #[serde(rename = "a")]
    A(u64),
    #[serde(rename = "b")]
    B { k: Option<bool> },
    #[serde(rename = "k")]
    K,
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
pub enum External {
    #[serde(rename = "a")]
    A(u64),
    #[serde(rename = "b")]
    B { k: Option<bool> },
    #[serde(rename = "k")]
    K,
    #[serde(rename = "")]
    Pair(u64, bool),
}

#[derive(Debug, Clone, Copy, PartialEq, Deserialize, Serialize)]
pub enum Unit {
    #[serde(rename = "a")]
    A,
    #[serde(rename = "b")]
    B,
    #[serde(rename = "k")]
    K,
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
#[serde(untagged)]
pub enum Untagged {
    Number(u64),
    Text(String),
    Strict(Strict),
    List(Vec<Unit>),
}

#[derive(Debug, PartialEq, Deserialize, Serialize)]
pub struct Pair(pub u64, pub Option<String>);

#[derive(Debug, PartialEq, Deserialize, Serialize)]
pub struct Wrap(pub Strict);

#[derive(Debug, PartialEq, Deserialize, Serialize)]
pub struct Keyed {
    pub a: BTreeMap<String, bool>,
    #[serde(default)]
    pub b: BTreeMap<String, Unit>,
}

#[derive(Deserialize)]
struct RawFields<'a> {
    #[serde(borrow)]
    a: Option<&'a serde_json::value::RawValue>,
    #[serde(borrow)]
    b: Option<&'a serde_json::value::RawValue>,
    #[serde(borrow)]
    k: Option<&'a serde_json::value::RawValue>,
}

const RAW_FIELDS: json::de::StructShape = json::de::StructShape {
    expecting: "struct RawFields",
    fields: &["a", "b", "k"],
    expected: &["a", "b", "k"],
    index: |key| ["a", "b", "k"].iter().position(|name| *name == key),
    deny_unknown_fields: false,
};

fn raw_fields(text: &str) {
    let mut fields = [None, None, None];
    let codec = json::from_str_raw_fields(text, &RAW_FIELDS, &mut fields).map(|()| {
        fields.map(|field| {
            field
                .filter(|raw| raw != "null")
                .map(std::borrow::Cow::into_owned)
        })
    });
    let serde = serde_json::from_str::<RawFields<'_>>(text)
        .map(|raw| [raw.a, raw.b, raw.k].map(|field| field.map(|raw| raw.get().to_owned())));
    match (codec, serde) {
        (Err(codec), serde)
            if refused_on_purpose("RawFields", text, &codec, serde.as_ref().err()) => {}
        (codec, serde) => assert_eq!(
            codec.map_err(|error| error.to_string()),
            serde.map_err(|error| error.to_string()),
            "raw fields of {text:?}"
        ),
    }
}

const UNBUFFERED: [&str; 6] = [
    "RawFields",
    "Strict",
    "Long",
    "Generic<u64>",
    "Generic<bool>",
    "Wrap",
];

fn refused_on_purpose(
    what: &str,
    text: &str,
    codec: &json::Error,
    serde: Option<&serde_json::Error>,
) -> bool {
    let message = codec.message();
    let both_refuse_it = UNBUFFERED.contains(&what)
        && serde.is_some_and(|serde| serde.to_string().starts_with("duplicate field"));
    let repeats = json::from_str::<Repeats>(text)
        .err()
        .is_some_and(|error| error.repeated_key().is_some());
    let aliased = what.ends_with("Loose") && message.starts_with("duplicate field");
    (codec.repeated_key().is_some() && (repeats || aliased) && !both_refuse_it)
        || message.starts_with("invalid type: sequence, expected struct")
        || message.starts_with("invalid type: sequence, expected internally tagged enum")
        || message.starts_with("invalid type: sequence, expected adjacently tagged enum")
        || (message.starts_with("data did not match any variant of untagged enum")
            && text.contains('['))
}

struct Repeats;

impl json::Decode for Repeats {
    fn decode(parser: &mut json::Parser<'_>) -> json::Result<Self> {
        match parser.peek() {
            Some(b'{') => {
                let mut keys = BTreeSet::new();
                json::de::decode_map(parser, &mut |parser, key| {
                    if keys.contains(&key) {
                        return Err(json::Error::duplicate_field(&key));
                    }
                    keys.insert(key);
                    Self::decode(parser).map(drop)
                })?;
            }
            Some(b'[') => {
                Vec::<Self>::decode(parser)?;
            }
            _ => {
                json::de::IgnoredAny::decode(parser)?;
            }
        }
        Ok(Self)
    }
}

fn shape<T>(
    what: &str,
    text: &str,
    values: Option<(&json::Value, &serde_json::Value)>,
    counts: &mut Counts,
) where
    T: json::Decode + json::Encode + DeserializeOwned + Serialize + PartialEq + Debug,
{
    let codec = json::from_str::<T>(text);
    let serde = serde_json::from_str::<T>(text);
    agree(what, text, codec, serde, counts);
    let mut passed = None;
    let mut reader = serde_json::Deserializer::from_str(text);
    let serde = serde_ignored::deserialize(&mut reader, |path| passed = Some(path.to_string()))
        .and_then(|read: T| reader.end().map(|()| read));
    ignored(
        what,
        text,
        json::from_str_with_ignored::<T>(text),
        serde,
        passed.as_deref(),
    );
    if let Some((codec_value, serde_value)) = values {
        through_value::<T>(what, text, codec_value, serde_value, counts);
    }
}

fn through_value<T>(
    what: &str,
    text: &str,
    codec_value: &json::Value,
    serde_value: &serde_json::Value,
    counts: &mut Counts,
) where
    T: json::Decode + json::Encode + DeserializeOwned + Serialize + PartialEq + Debug,
{
    let mut passed = None;
    let serde = serde_ignored::deserialize(serde_value.clone(), |path| {
        passed = Some(path.to_string());
    });
    let codec = json::from_value_with_ignored::<T>(codec_value);
    ignored(what, text, codec, serde, passed.as_deref());
    let serde = serde_json::from_value::<T>(serde_value.clone());
    let by_ref = json::from_value_ref::<T>(codec_value);
    let codec = json::from_value::<T>(codec_value.clone());
    let both = (
        codec.as_ref().map_err(ToString::to_string),
        by_ref.as_ref().map_err(ToString::to_string),
    );
    assert_eq!(
        both.0, both.1,
        "{what} from a value and a borrowed one of {text:?}"
    );
    if !crate::holds_float(codec_value) {
        let read = json::from_str::<T>(&json::encode_string(codec_value));
        match (&codec, &read) {
            (Ok(walked), Ok(read)) => {
                assert_eq!(walked, read, "{what}, walked and read, of {text:?}");
            }
            (Err(_), Err(_)) => {}
            _ => panic!("{what} of {text:?}: walked {codec:?}, read from its text {read:?}"),
        }
    }
    agree(what, text, codec, serde, counts);
}

const BUFFERED: [&str; 6] = [
    "Tagged",
    "Tagged2",
    "Adjacent",
    "Untagged",
    "Vec<Tagged>",
    "grown Tagged",
];

fn ignored<T: PartialEq + Debug>(
    what: &str,
    text: &str,
    codec: json::Result<(T, Option<String>)>,
    serde: serde_json::Result<T>,
    passed: Option<&str>,
) {
    match (codec, serde) {
        (Err(codec), serde) if refused_on_purpose(what, text, &codec, serde.as_ref().err()) => {}
        (Ok((codec, codec_passed)), Ok(serde)) => {
            assert_eq!(
                codec, serde,
                "{what} of {text:?}, tracking keys passed over"
            );
            if !BUFFERED.contains(&what) {
                assert_eq!(
                    codec_passed.as_deref(),
                    passed,
                    "the key {what} passed over in {text:?}"
                );
            }
        }
        (codec, serde) => assert_eq!(
            codec
                .map(|(read, _)| read)
                .map_err(|error| error.to_string()),
            serde.map_err(|error| error.to_string()),
            "{what} of {text:?}, tracking keys passed over"
        ),
    }
}

fn agree<T>(
    what: &str,
    text: &str,
    codec: json::Result<T>,
    serde: serde_json::Result<T>,
    counts: &mut Counts,
) where
    T: json::Encode + Serialize + PartialEq + Debug,
{
    match (codec, serde) {
        (Err(codec), serde) if refused_on_purpose(what, text, &codec, serde.as_ref().err()) => {
            counts.reach("shape-refused");
        }
        (Ok(codec), Ok(serde)) => {
            assert_eq!(codec, serde, "{what} of {text:?}");
            let written = serde_json::to_string(&serde).expect("serde writes what it read");
            assert_eq!(json::encode_string(&codec), written, "{what} of {text:?}");
            let value = serde_json::to_value(&serde).expect("serde writes what it read");
            assert_eq!(
                json::encode_string(&json::encode_value(&codec)),
                value.to_string(),
                "{what} as a value, of {text:?}"
            );
            counts.reach("shape-read");
        }
        (Err(codec), Err(serde)) => {
            crate::api::error(text, &codec, &serde);
            counts.reach("shape-refused");
        }
        (codec, serde) => panic!("{what} of {text:?}: the codec gives {codec:?}, serde {serde:?}"),
    }
}

fn pair_mismatch(values: Option<(&json::Value, &serde_json::Value)>) -> bool {
    values
        .and_then(|(codec, _)| codec.get(""))
        .is_some_and(|pair| pair.is_object() || pair.as_array().is_some_and(Vec::is_empty))
}

const GROWN_ENTRIES: usize = 70;

fn grown(text: &str, values: Option<(&json::Value, &serde_json::Value)>, counts: &mut Counts) {
    let Some((json::Value::Object(codec), serde_json::Value::Object(serde))) = values else {
        return;
    };
    let (mut codec, mut serde) = (codec.clone(), serde.clone());
    for at in 0..GROWN_ENTRIES {
        codec.insert(format!("x{at:02}"), at.into());
        serde.insert(format!("x{at:02}"), at.into());
    }
    let grown_text = serde_json::Value::Object(serde.clone()).to_string();
    assert_eq!(
        json::check(&grown_text).map_err(|error| error.to_string()),
        Ok(()),
        "a grown object of distinct keys, of {text:?}"
    );
    let (codec, serde) = (json::Value::Object(codec), serde_json::Value::Object(serde));
    through_value::<Strict>("grown Strict", text, &codec, &serde, counts);
    through_value::<Loose>("grown Loose", text, &codec, &serde, counts);
    through_value::<Flat>("grown Flat", text, &codec, &serde, counts);
    through_value::<Tagged>("grown Tagged", text, &codec, &serde, counts);
}

pub fn check(text: &str, values: Option<(&json::Value, &serde_json::Value)>, counts: &mut Counts) {
    raw_fields(text);
    grown(text, values, counts);
    shape::<Strict>("Strict", text, values, counts);
    shape::<Long>("Long", text, values, counts);
    shape::<Loose>("Loose", text, values, counts);
    shape::<Generic<u64>>("Generic<u64>", text, values, counts);
    shape::<Generic<bool>>("Generic<bool>", text, values, counts);
    shape::<Flat>("Flat", text, values, counts);
    shape::<Tagged>("Tagged", text, values, counts);
    shape::<FlatTagged>("FlatTagged", text, values, counts);
    shape::<Tagged2>("Tagged2", text, values, counts);
    shape::<Adjacent>("Adjacent", text, values, counts);
    shape::<External>(
        "External",
        text,
        values.filter(|_| !pair_mismatch(values)),
        counts,
    );
    shape::<Unit>("Unit", text, values, counts);
    shape::<Untagged>("Untagged", text, values, counts);
    shape::<Pair>("Pair", text, values, counts);
    shape::<Wrap>("Wrap", text, values, counts);
    shape::<Keyed>("Keyed", text, values, counts);
    shape::<Vec<Tagged>>("Vec<Tagged>", text, values, counts);
    shape::<Vec<Inner>>("Vec<Inner>", text, values, counts);
}
