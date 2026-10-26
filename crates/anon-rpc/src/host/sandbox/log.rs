//! The guest's §13 log calls, as the host retains them.

use serde_json::Value as Json;

use super::Host;
use crate::{LogArg, LogEntry, LogLevel};

impl Host {
    pub(super) fn log(&self, args: &Json, bytes: &[u8]) {
        let level = match args.get("level").and_then(Json::as_str) {
            Some("debug") => LogLevel::Debug,
            Some("warn") => LogLevel::Warn,
            Some("error") => LogLevel::Error,
            _ => LogLevel::Info,
        };
        let args = args
            .get("args")
            .and_then(Json::as_array)
            .into_iter()
            .flatten()
            .map(|arg| log_arg(arg, bytes))
            .collect();
        self.shared.logs.push(LogEntry { level, args });
    }
}

/// A logged value, as the prelude encodes it: JSON scalars and arrays as
/// themselves, and tagged objects for `undefined`, non-finite numbers, bytes
/// (a range of the event's bytes) and objects.
fn log_arg(value: &Json, bytes: &[u8]) -> LogArg {
    match value {
        Json::String(s) => LogArg::String(s.clone()),
        Json::Number(n) => LogArg::Number(n.as_f64().unwrap_or(f64::NAN)),
        Json::Bool(b) => LogArg::Bool(*b),
        Json::Null => LogArg::Null,
        Json::Array(items) => LogArg::Array(items.iter().map(|i| log_arg(i, bytes)).collect()),
        Json::Object(tagged) => match tagged.iter().next() {
            Some((tag, _)) if tag == "undefined" => LogArg::Undefined,
            Some((tag, Json::String(n))) if tag == "number" => {
                LogArg::Number(n.parse().unwrap_or(f64::NAN))
            }
            Some((tag, Json::Array(range))) if tag == "bytes" => {
                let at = |i: usize| range.get(i).and_then(Json::as_u64).unwrap_or(0) as usize;
                let (start, len) = (at(0), at(1));
                LogArg::Bytes(
                    start
                        .checked_add(len)
                        .and_then(|end| bytes.get(start..end))
                        .unwrap_or_default()
                        .to_vec(),
                )
            }
            Some((tag, Json::Array(entries))) if tag == "object" => LogArg::Object(
                entries
                    .iter()
                    .filter_map(|entry| {
                        let key = entry.get(0)?.as_str()?.to_owned();
                        Some((key, log_arg(entry.get(1)?, bytes)))
                    })
                    .collect(),
            ),
            _ => LogArg::String(value.to_string()),
        },
    }
}
