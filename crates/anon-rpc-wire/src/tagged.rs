use anon_rpc::LogArg;
use ct_base64::Alphabet;
use json::{Map, Number, Value};

use crate::WireError;

pub const NESTING_MAX: usize = 128;

enum Decoded<'a, T> {
    Leaf(T),
    Array(&'a [Value]),
    Entries(&'a [Value]),
}

enum Encoded<'a, T> {
    Leaf(Value),
    Array(&'a [T]),
    Entries(&'static str, &'a [(String, T)]),
}

trait Tagged: Sized {
    const WHAT: &'static str;

    fn invalid() -> WireError;
    fn decoded(json: &Value) -> Result<Decoded<'_, Self>, WireError>;
    fn encoded(&self) -> Encoded<'_, Self>;
    fn array(items: Vec<Self>) -> Self;
    fn entries(entries: Vec<(String, Self)>) -> Self;
}

impl Tagged for anon_rpc::Value {
    const WHAT: &'static str = "plain value";

    fn invalid() -> WireError {
        WireError::unsupported("a plain value object is not a known tag")
    }

    fn decoded(json: &Value) -> Result<Decoded<'_, Self>, WireError> {
        Ok(Decoded::Leaf(match json {
            Value::Null => Self::Null,
            Value::Bool(b) => Self::Bool(*b),
            Value::Number(n) => Self::Number(n.as_f64().unwrap_or(f64::NAN)),
            Value::String(s) => Self::String(s.clone()),
            Value::Array(items) => return Ok(Decoded::Array(items)),
            Value::Object(object) => match tag(object).ok_or_else(Self::invalid)? {
                ("undefined", Value::Bool(true)) => Self::Undefined,
                ("number", Value::String(name)) => {
                    Self::Number(special_number(name).ok_or_else(Self::invalid)?)
                }
                ("bytes", content) => Self::Bytes(base64(content, Self::WHAT)?),
                ("arrayBuffer", content) => Self::ArrayBuffer(base64(content, Self::WHAT)?),
                ("map", Value::Array(pairs)) => return Ok(Decoded::Entries(pairs)),
                _ => return Err(Self::invalid()),
            },
        }))
    }

    fn encoded(&self) -> Encoded<'_, Self> {
        Encoded::Leaf(match self {
            Self::Undefined => single("undefined", Value::Bool(true)),
            Self::Null => Value::Null,
            Self::Bool(b) => Value::Bool(*b),
            Self::Number(n) => number_json(*n),
            Self::String(s) => Value::String(s.clone()),
            Self::Bytes(bytes) => single("bytes", base64_json(bytes)),
            Self::ArrayBuffer(bytes) => single("arrayBuffer", base64_json(bytes)),
            Self::Array(items) => return Encoded::Array(items),
            Self::Map(entries) => return Encoded::Entries("map", entries),
        })
    }

    fn array(items: Vec<Self>) -> Self {
        Self::Array(items)
    }

    fn entries(entries: Vec<(String, Self)>) -> Self {
        Self::Map(entries)
    }
}

impl Tagged for LogArg {
    const WHAT: &'static str = "log";

    fn invalid() -> WireError {
        WireError::unsupported("a log argument object is not a known tag")
    }

    fn decoded(json: &Value) -> Result<Decoded<'_, Self>, WireError> {
        Ok(Decoded::Leaf(match json {
            Value::Null => Self::Null,
            Value::Bool(b) => Self::Bool(*b),
            Value::Number(n) => Self::Number(n.as_f64().unwrap_or(f64::NAN)),
            Value::String(s) => Self::String(s.clone()),
            Value::Array(items) => return Ok(Decoded::Array(items)),
            Value::Object(object) => match tag(object).ok_or_else(Self::invalid)? {
                ("undefined", Value::Bool(true)) => Self::Undefined,
                ("number", Value::String(name)) => {
                    Self::Number(special_number(name).ok_or_else(Self::invalid)?)
                }
                ("bytes", content) => Self::Bytes(base64(content, Self::WHAT)?),
                ("object", Value::Array(pairs)) => return Ok(Decoded::Entries(pairs)),
                _ => return Err(Self::invalid()),
            },
        }))
    }

    fn encoded(&self) -> Encoded<'_, Self> {
        Encoded::Leaf(match self {
            Self::String(s) => Value::String(s.clone()),
            Self::Number(n) => number_json(*n),
            Self::Bool(b) => Value::Bool(*b),
            Self::Undefined => single("undefined", Value::Bool(true)),
            Self::Bytes(bytes) => single("bytes", base64_json(bytes)),
            Self::Array(items) => return Encoded::Array(items),
            Self::Object(entries) => return Encoded::Entries("object", entries),
            _ => Value::Null,
        })
    }

    fn array(items: Vec<Self>) -> Self {
        Self::Array(items)
    }

    fn entries(entries: Vec<(String, Self)>) -> Self {
        Self::Object(entries)
    }
}

pub fn value(json: &Value) -> Result<anon_rpc::Value, WireError> {
    decode(json)
}

pub fn value_json(value: &anon_rpc::Value) -> Value {
    encode(value)
}

pub fn log_arg(json: &Value) -> Result<LogArg, WireError> {
    decode(json)
}

pub fn log_arg_json(arg: &LogArg) -> Value {
    encode(arg)
}

enum DecodeFrame<'a, T> {
    Array(std::slice::Iter<'a, Value>, Vec<T>),
    Entries(std::slice::Iter<'a, Value>, String, Vec<(String, T)>),
}

impl<'a, T: Tagged> DecodeFrame<'a, T> {
    fn accept(&mut self, item: T) {
        match self {
            Self::Array(_, items) => items.push(item),
            Self::Entries(_, key, entries) => entries.push((std::mem::take(key), item)),
        }
    }

    fn next_child(&mut self) -> Result<Option<&'a Value>, WireError> {
        match self {
            Self::Array(items, _) => Ok(items.next()),
            Self::Entries(pairs, key, _) => {
                let Some(pair) = pairs.next() else {
                    return Ok(None);
                };
                let Some([Value::String(name), content]) = pair.as_array().map(Vec::as_slice)
                else {
                    return Err(T::invalid());
                };
                key.clone_from(name);
                Ok(Some(content))
            }
        }
    }

    fn close(self) -> T {
        match self {
            Self::Array(_, items) => T::array(items),
            Self::Entries(_, _, entries) => T::entries(entries),
        }
    }
}

fn decode<T: Tagged>(json: &Value) -> Result<T, WireError> {
    let mut frames: Vec<DecodeFrame<'_, T>> = Vec::new();
    let mut pending = Some(json);
    let mut finished = None;
    // Bound: each pass decodes one node of the finite document or closes one of at most
    // NESTING_MAX open containers.
    loop {
        if let Some(node) = pending.take() {
            let frame = match T::decoded(node)? {
                Decoded::Leaf(leaf) => {
                    finished = Some(leaf);
                    None
                }
                Decoded::Array(items) => Some(DecodeFrame::Array(items.iter(), Vec::new())),
                Decoded::Entries(pairs) => Some(DecodeFrame::Entries(
                    pairs.iter(),
                    String::new(),
                    Vec::new(),
                )),
            };
            if let Some(frame) = frame {
                if frames.len() == NESTING_MAX {
                    return Err(too_deep(T::WHAT));
                }
                frames.push(frame);
            }
        }
        let Some(top) = frames.last_mut() else {
            return finished.ok_or_else(T::invalid);
        };
        if let Some(item) = finished.take() {
            top.accept(item);
        }
        match top.next_child()? {
            Some(child) => pending = Some(child),
            None => finished = frames.pop().map(DecodeFrame::close),
        }
    }
}

enum EncodeFrame<'a, T> {
    Array(std::slice::Iter<'a, T>, Vec<Value>),
    Entries(
        &'static str,
        std::slice::Iter<'a, (String, T)>,
        &'a str,
        Vec<Value>,
    ),
}

impl<'a, T: Tagged> EncodeFrame<'a, T> {
    fn accept(&mut self, item: Value) {
        match self {
            Self::Array(_, items) => items.push(item),
            Self::Entries(_, _, key, entries) => {
                entries.push(Value::Array(vec![Value::String((*key).to_owned()), item]));
            }
        }
    }

    fn next_child(&mut self) -> Option<&'a T> {
        match self {
            Self::Array(items, _) => items.next(),
            Self::Entries(_, pairs, key, _) => {
                let (name, item) = pairs.next()?;
                *key = name;
                Some(item)
            }
        }
    }

    fn close(self) -> Value {
        match self {
            Self::Array(_, items) => Value::Array(items),
            Self::Entries(tag, _, _, entries) => single(tag, Value::Array(entries)),
        }
    }
}

fn encode<T: Tagged>(root: &T) -> Value {
    let mut frames: Vec<EncodeFrame<'_, T>> = Vec::new();
    let mut pending = Some(root);
    let mut finished = None;
    // Bound: each pass encodes one node of the finite value or closes one open container.
    loop {
        if let Some(node) = pending.take() {
            match node.encoded() {
                Encoded::Leaf(leaf) => finished = Some(leaf),
                Encoded::Array(items) => frames.push(EncodeFrame::Array(items.iter(), Vec::new())),
                Encoded::Entries(tag, entries) => {
                    frames.push(EncodeFrame::Entries(tag, entries.iter(), "", Vec::new()));
                }
            }
        }
        let Some(top) = frames.last_mut() else {
            return finished.unwrap_or(Value::Null);
        };
        if let Some(item) = finished.take() {
            top.accept(item);
        }
        match top.next_child() {
            Some(child) => pending = Some(child),
            None => finished = frames.pop().map(EncodeFrame::close),
        }
    }
}

fn too_deep(what: &str) -> WireError {
    WireError::unsupported(format!(
        "a {what} nests deeper than {NESTING_MAX} arrays and maps"
    ))
}

fn tag(object: &Map<String, Value>) -> Option<(&str, &Value)> {
    let mut entries = object.iter();
    match (entries.next(), entries.next()) {
        (Some((tag, content)), None) => Some((tag.as_str(), content)),
        _ => None,
    }
}

fn base64(encoded: &Value, what: &str) -> Result<Vec<u8>, WireError> {
    encoded
        .as_str()
        .and_then(|encoded| {
            ct_base64::vartime_decode_in_place(encoded.as_bytes().to_vec(), Alphabet::Standard).ok()
        })
        .ok_or_else(|| WireError::unsupported(format!("{what} bytes are not base64")))
}

fn special_number(name: &str) -> Option<f64> {
    Some(match name {
        "NaN" => f64::NAN,
        "Infinity" => f64::INFINITY,
        "-Infinity" => f64::NEG_INFINITY,
        "-0" => -0.0,
        _ => return None,
    })
}

fn number_json(n: f64) -> Value {
    match Number::from_f64(n) {
        Some(number) if !(n == 0.0 && n.is_sign_negative()) => Value::Number(number),
        _ if n.is_nan() => special("NaN"),
        _ if n == 0.0 => special("-0"),
        _ if n > 0.0 => special("Infinity"),
        _ => special("-Infinity"),
    }
}

fn special(name: &str) -> Value {
    single("number", Value::String(name.to_owned()))
}

fn base64_json(bytes: &[u8]) -> Value {
    Value::String(ct_base64::encode(bytes, Alphabet::Standard))
}

fn single(tag: &str, content: Value) -> Value {
    let mut object = Map::with_capacity(1);
    object.insert(tag.to_owned(), content);
    Value::Object(object)
}
