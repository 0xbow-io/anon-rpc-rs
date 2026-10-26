//! The two unions of the wire, `AnonRpcValue` and `LogArg`: JSON scalars and
//! arrays stand for themselves, and every object is a tag.

use anon_rpc::LogArg;
use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde_json::{Map, Number, Value, json};

use crate::WireError;

/// The only field of a tag object.
fn tag(object: &Map<String, Value>) -> Option<(&str, &Value)> {
    let mut entries = object.iter();
    match (entries.next(), entries.next()) {
        (Some((tag, content)), None) => Some((tag.as_str(), content)),
        _ => None,
    }
}

/// `[[key, value], ...]`, each value decoded by `item`.
fn entries<T>(
    pairs: &[Value],
    item: impl Fn(&Value) -> Result<T, WireError>,
    invalid: impl Fn() -> WireError,
) -> Result<Vec<(String, T)>, WireError> {
    pairs
        .iter()
        .map(|pair| match pair.as_array().map(Vec::as_slice) {
            Some([Value::String(key), content]) => Ok((key.clone(), item(content)?)),
            _ => Err(invalid()),
        })
        .collect()
}

fn base64(encoded: &Value, what: &str) -> Result<Vec<u8>, WireError> {
    encoded
        .as_str()
        .and_then(|encoded| STANDARD.decode(encoded).ok())
        .ok_or_else(|| WireError::unsupported(format!("{what} bytes are not base64")))
}

/// A number JSON cannot carry, from its tag: NaN, an infinity or -0.
fn special_number(name: &str) -> Option<f64> {
    Some(match name {
        "NaN" => f64::NAN,
        "Infinity" => f64::INFINITY,
        "-Infinity" => f64::NEG_INFINITY,
        "-0" => -0.0,
        _ => return None,
    })
}

/// A number as JSON carries it: a JSON number when it is finite and not -0,
/// else `{"number": name}`.
fn number_json(n: f64) -> Value {
    match Number::from_f64(n) {
        Some(number) if !(n == 0.0 && n.is_sign_negative()) => Value::Number(number),
        _ if n.is_nan() => json!({ "number": "NaN" }),
        _ if n == 0.0 => json!({ "number": "-0" }),
        _ if n > 0.0 => json!({ "number": "Infinity" }),
        _ => json!({ "number": "-Infinity" }),
    }
}

/// A plain value (SPEC §9.4) from its tagged JSON.
pub fn value(json: &Value) -> Result<anon_rpc::Value, WireError> {
    let invalid = || WireError::unsupported("a plain value object is not a known tag");
    Ok(match json {
        Value::Null => anon_rpc::Value::Null,
        Value::Bool(b) => anon_rpc::Value::Bool(*b),
        Value::Number(n) => anon_rpc::Value::Number(n.as_f64().unwrap_or(f64::NAN)),
        Value::String(s) => anon_rpc::Value::String(s.clone()),
        Value::Array(items) => {
            anon_rpc::Value::Array(items.iter().map(value).collect::<Result<_, _>>()?)
        }
        Value::Object(object) => match tag(object).ok_or_else(invalid)? {
            ("undefined", Value::Bool(true)) => anon_rpc::Value::Undefined,
            ("number", Value::String(name)) => {
                anon_rpc::Value::Number(special_number(name).ok_or_else(invalid)?)
            }
            ("bytes", content) => anon_rpc::Value::Bytes(base64(content, "plain value")?),
            ("arrayBuffer", content) => {
                anon_rpc::Value::ArrayBuffer(base64(content, "plain value")?)
            }
            ("map", Value::Array(pairs)) => anon_rpc::Value::Map(entries(pairs, value, invalid)?),
            _ => return Err(invalid()),
        },
    })
}

/// The tagged JSON of a plain value.
pub fn value_json(value: &anon_rpc::Value) -> Value {
    match value {
        anon_rpc::Value::Undefined => json!({ "undefined": true }),
        anon_rpc::Value::Null => Value::Null,
        anon_rpc::Value::Bool(b) => json!(b),
        anon_rpc::Value::Number(n) => number_json(*n),
        anon_rpc::Value::String(s) => json!(s),
        anon_rpc::Value::Bytes(bytes) => json!({ "bytes": STANDARD.encode(bytes) }),
        anon_rpc::Value::ArrayBuffer(bytes) => json!({ "arrayBuffer": STANDARD.encode(bytes) }),
        anon_rpc::Value::Array(items) => Value::Array(items.iter().map(value_json).collect()),
        anon_rpc::Value::Map(entries) => json!({
            "map": entries
                .iter()
                .map(|(key, item)| json!([key, value_json(item)]))
                .collect::<Vec<_>>(),
        }),
    }
}

/// The tagged JSON of a log argument.
pub fn log_arg_json(arg: &LogArg) -> Value {
    match arg {
        LogArg::String(s) => json!(s),
        LogArg::Number(n) => number_json(*n),
        LogArg::Bool(b) => json!(b),
        LogArg::Null => Value::Null,
        LogArg::Undefined => json!({ "undefined": true }),
        LogArg::Bytes(bytes) => json!({ "bytes": STANDARD.encode(bytes) }),
        LogArg::Array(items) => Value::Array(items.iter().map(log_arg_json).collect()),
        LogArg::Object(entries) => json!({
            "object": entries
                .iter()
                .map(|(key, item)| json!([key, log_arg_json(item)]))
                .collect::<Vec<_>>(),
        }),
        _ => Value::Null,
    }
}

/// A log argument from its tagged JSON.
pub fn log_arg(json: &Value) -> Result<LogArg, WireError> {
    let invalid = || WireError::unsupported("a log argument object is not a known tag");
    Ok(match json {
        Value::Null => LogArg::Null,
        Value::Bool(b) => LogArg::Bool(*b),
        Value::Number(n) => LogArg::Number(n.as_f64().unwrap_or(f64::NAN)),
        Value::String(s) => LogArg::String(s.clone()),
        Value::Array(items) => LogArg::Array(items.iter().map(log_arg).collect::<Result<_, _>>()?),
        Value::Object(object) => match tag(object).ok_or_else(invalid)? {
            ("undefined", Value::Bool(true)) => LogArg::Undefined,
            ("number", Value::String(name)) => {
                LogArg::Number(special_number(name).ok_or_else(invalid)?)
            }
            ("bytes", content) => LogArg::Bytes(base64(content, "log")?),
            ("object", Value::Array(pairs)) => LogArg::Object(entries(pairs, log_arg, invalid)?),
            _ => return Err(invalid()),
        },
    })
}
