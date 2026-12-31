#![expect(
    clippy::missing_panics_doc,
    reason = "a differential target panics on the first disagreement by design"
)]

pub mod oracle;

use std::{fmt::Write as _, future::Future as _};

use anon_rpc_wire as wire;
use serde::{Serialize, de::DeserializeOwned};

#[derive(Debug, Default)]
pub struct Counts {
    pub documents: u64,
    pub accepted: u64,
    pub refused: u64,
    pub tagged: u64,
    pub tagged_refused: u64,
    pub value_refused: u64,
    pub base64: u64,
    pub base64_refused: u64,
    pub repeated_key: u64,
    pub struct_array: u64,
    pub not_utf8: u64,
    pub text_bodies: u64,
    pub binary_bodies: u64,
    pub view_headers: u64,
}

struct Input<'a> {
    data: &'a [u8],
    at: usize,
}

impl Input<'_> {
    fn byte(&mut self) -> u8 {
        let byte = self.data.get(self.at).copied().unwrap_or(0);
        self.at += 1;
        byte
    }

    fn below(&mut self, bound: u8) -> u8 {
        self.byte() % bound
    }

    fn done(&self) -> bool {
        self.at >= self.data.len()
    }
}

pub const KINDS: usize = 22;

pub const KIND_NAMES: [&str; KINDS] = [
    "Redirect",
    "LogLevel",
    "LogEntry",
    "TorInit",
    "WorkerSettings",
    "SpecifierInit",
    "WorkerStart",
    "ReplacingInit",
    "PoolInit",
    "PoolGroup",
    "RequestHead",
    "ResponseHead",
    "BufferedRequest",
    "BufferedResponse",
    "ProviderRequest",
    "ProviderResponse",
    "HttpProviderInit",
    "RpcCall",
    "Failure",
    "NymCover",
    "NymInit",
    "NoxInit",
];

pub fn generate(kind: usize, data: &[u8]) -> String {
    document(kind, &mut Input { data, at: 0 })
}

pub fn oracle_outcome(kind: usize, bytes: &[u8]) -> Result<String, String> {
    fn one<O: DeserializeOwned + Serialize>(bytes: &[u8]) -> Result<String, String> {
        let parsed = oracle::parse::<O>(bytes, "case")?;
        Ok(String::from_utf8(oracle::render(&parsed)).expect("serde_json writes UTF-8"))
    }
    use oracle as o;
    match kind {
        0 => one::<o::Redirect>(bytes),
        1 => one::<o::LogLevel>(bytes),
        2 => one::<o::LogEntry>(bytes),
        3 => one::<o::TorInit>(bytes),
        4 => one::<o::WorkerSettings>(bytes),
        5 => one::<o::SpecifierInit>(bytes),
        6 => one::<o::WorkerStart>(bytes),
        7 => one::<o::ReplacingInit>(bytes),
        8 => one::<o::PoolInit>(bytes),
        9 => one::<o::PoolGroup>(bytes),
        10 => one::<o::RequestHead>(bytes),
        11 => one::<o::ResponseHead>(bytes),
        12 => one::<o::BufferedRequest>(bytes),
        13 => one::<o::BufferedResponse>(bytes),
        14 => one::<o::ProviderRequest>(bytes),
        15 => one::<o::ProviderResponse>(bytes),
        16 => one::<o::HttpProviderInit>(bytes),
        17 => one::<o::RpcCall>(bytes),
        18 => one::<o::Failure>(bytes),
        19 => one::<o::NymCover>(bytes),
        20 => one::<o::NymInit>(bytes),
        _ => one::<o::NoxInit>(bytes),
    }
}

pub fn exempt(kind: usize, bytes: &[u8]) -> bool {
    fn one<N: json::Decode>(bytes: &[u8]) -> bool {
        std::str::from_utf8(bytes).is_err() || repeats_key::<N>(bytes) || struct_array::<N>(bytes)
    }
    match kind {
        0 => one::<wire::Redirect>(bytes),
        1 => one::<wire::LogLevel>(bytes),
        2 => one::<wire::LogEntry>(bytes),
        3 => one::<wire::TorInit>(bytes),
        4 => one::<wire::WorkerSettings>(bytes),
        5 => one::<wire::SpecifierInit>(bytes),
        6 => one::<wire::WorkerStart>(bytes),
        7 => one::<wire::ReplacingInit>(bytes),
        8 => one::<wire::PoolInit>(bytes),
        9 => one::<wire::PoolGroup>(bytes),
        10 => one::<wire::RequestHead>(bytes),
        11 => one::<wire::ResponseHead>(bytes),
        12 => one::<wire::BufferedRequest>(bytes),
        13 => one::<wire::BufferedResponse>(bytes),
        14 => one::<wire::ProviderRequest>(bytes),
        15 => one::<wire::ProviderResponse>(bytes),
        16 => one::<wire::HttpProviderInit>(bytes),
        17 => one::<wire::RpcCall>(bytes),
        18 => one::<wire::Failure>(bytes),
        19 => one::<wire::NymCover>(bytes),
        20 => one::<wire::NymInit>(bytes),
        _ => one::<wire::NoxInit>(bytes),
    }
}

const ENUM_NAMES: &[&str] = &[
    "follow", "manual", "error", "debug", "info", "warn", "result", "full", "reduced",
];

const KEYS: &[&str] = &[
    "head", "body", "url", "status", "headers", "method", "fields", "redirect", "x", "",
];

const TAGS: &[&str] = &[
    "undefined",
    "number",
    "bytes",
    "arrayBuffer",
    "map",
    "object",
];

const STRINGS: &[&str] = &[
    "",
    "aGk=",
    "aGl=",
    "aGk",
    "AA==",
    "////",
    "QUJD\nREVG",
    "NaN",
    "-0",
    "Infinity",
    "-Infinity",
    "GET",
    "post",
    "TRACE",
    "https://example.com/",
    "follow",
    "manual",
    "error",
    "k",
    "\u{e9}t\u{e9}",
    "a\\\"b",
    "\\ud800",
];

const NUMBERS: &[&str] = &[
    "0",
    "-0",
    "1",
    "-1",
    "1.5",
    "1e3",
    "1E-3",
    "65535",
    "65536",
    "4294967295",
    "4294967296",
    "18446744073709551615",
    "18446744073709551616",
    "-9223372036854775809",
    "1e400",
    "0.1",
    "123456789012345678901234567890",
    "2.5e-324",
];

fn push_string(out: &mut String, input: &mut Input<'_>) {
    let pick = usize::from(input.below(u8::MAX));
    if pick < STRINGS.len() * 8 {
        let _ = write!(out, "\"{}\"", STRINGS[pick % STRINGS.len()]);
    } else {
        out.push('"');
        // Bound: at most 15 raw bytes.
        for _ in 0..input.below(16) {
            let byte = input.byte();
            match byte {
                b'"' | b'\\' => out.push('\\'),
                0..0x20 => {
                    let _ = write!(out, "\\u{byte:04x}");
                    continue;
                }
                _ => {}
            }
            out.push(char::from(byte));
        }
        out.push('"');
    }
}

fn push_scalar(out: &mut String, input: &mut Input<'_>) {
    match input.below(6) {
        0 => out.push_str("null"),
        1 => out.push_str(if input.below(2) == 0 { "true" } else { "false" }),
        2 | 3 => out.push_str(NUMBERS[usize::from(input.below(u8::MAX)) % NUMBERS.len()]),
        _ => push_string(out, input),
    }
}

fn push_key(out: &mut String, input: &mut Input<'_>, keys: &[&str]) {
    let pick = usize::from(input.below(u8::MAX));
    if pick < 200 && !keys.is_empty() {
        let _ = write!(out, "\"{}\"", keys[pick % keys.len()]);
    } else if pick < 240 {
        let _ = write!(out, "\"{}\"", KEYS[pick % KEYS.len()]);
    } else {
        let _ = write!(out, "\"{}\"", TAGS[pick % TAGS.len()]);
    }
}

fn space(out: &mut String, input: &mut Input<'_>) {
    if input.below(8) == 0 {
        out.push_str([" ", "\n", "\t", "\r\n "][usize::from(input.below(4))]);
    }
}

enum Open {
    Array(u8),
    Object(u8),
}

fn push_value(out: &mut String, input: &mut Input<'_>, keys: &[&str], depth_max: u8) {
    let mut open: Vec<Open> = Vec::new();
    let mut start = true;
    // Bound: each pass writes one token; containers hold at most 4 items and nest at most
    // depth_max deep, and the input bytes run out after finitely many passes.
    loop {
        if start {
            start = false;
            let nest = open.len() < usize::from(depth_max) && !input.done();
            match input.below(if nest { 8 } else { 4 }) {
                4 | 5 => {
                    out.push('[');
                    open.push(Open::Array(input.below(5)));
                }
                6 | 7 => {
                    out.push('{');
                    open.push(Open::Object(input.below(5)));
                }
                _ => push_scalar(out, input),
            }
        }
        let Some(top) = open.last_mut() else { return };
        let (left, object) = match top {
            Open::Array(left) => (left, false),
            Open::Object(left) => (left, true),
        };
        if *left == 0 {
            out.push(if object { '}' } else { ']' });
            open.pop();
            continue;
        }
        *left -= 1;
        if !matches!(out.chars().last(), Some('[' | '{')) {
            out.push(',');
        }
        space(out, input);
        if object {
            push_key(out, input, keys);
            out.push(':');
        }
        start = true;
    }
}

fn push_base64(out: &mut String, input: &mut Input<'_>) {
    let len = usize::from(input.below(40));
    let raw: Vec<u8> = (0..len).map(|_| input.byte()).collect();
    let _ = write!(
        out,
        "\"{}\"",
        ct_base64::encode(&raw, ct_base64::Alphabet::Standard)
    );
}

fn push_tagged(out: &mut String, input: &mut Input<'_>, depth_max: u8) {
    let mut open = 0_u8;
    // Bound: at most depth_max nested containers, each opened once per pass.
    loop {
        let nest = open < depth_max;
        match input.below(if nest { 10 } else { 7 }) {
            0 => out.push_str("{\"undefined\":true}"),
            1 => {
                let name = ["NaN", "Infinity", "-Infinity", "-0", "1"][usize::from(input.below(5))];
                let _ = write!(out, "{{\"number\":\"{name}\"}}");
            }
            2 | 3 => {
                let tag = ["bytes", "arrayBuffer"][usize::from(input.below(2))];
                let _ = write!(out, "{{\"{tag}\":");
                push_base64(out, input);
                out.push('}');
            }
            4..=6 => push_scalar(out, input),
            7 => {
                out.push('[');
                open += 1;
                continue;
            }
            _ => {
                let tag = ["map", "object"][usize::from(input.below(2))];
                let _ = write!(out, "{{\"{tag}\":[[\"k\",");
                open += 1;
                continue;
            }
        }
        break;
    }
    // Bound: closes the containers opened above, at most depth_max.
    for _ in 0..open {
        out.push_str(if input.below(2) == 0 { "]" } else { "]]]}" });
    }
}

fn push_typed(out: &mut String, input: &mut Input<'_>, key: &str) {
    match key {
        "level" => {
            let _ = write!(
                out,
                "\"{}\"",
                ["debug", "info", "warn", "error"][usize::from(input.below(4))]
            );
        }
        "redirect" => {
            let _ = write!(
                out,
                "\"{}\"",
                ["follow", "manual", "error"][usize::from(input.below(3))]
            );
        }
        "args" => {
            out.push('[');
            // Bound: at most 3 arguments.
            for index in 0..input.below(4) {
                if index > 0 {
                    out.push(',');
                }
                push_tagged(out, input, 3);
            }
            out.push(']');
        }
        "config" | "fields" | "params" | "details" | "result" => push_tagged(out, input, 3),
        "headers" => {
            out.push('[');
            // Bound: at most 2 pairs.
            for index in 0..input.below(3) {
                if index > 0 {
                    out.push(',');
                }
                out.push('[');
                push_string(out, input);
                out.push(',');
                push_string(out, input);
                out.push(']');
            }
            out.push(']');
        }
        "body" => {
            if input.below(2) == 0 {
                push_base64(out, input);
            } else {
                push_scalar(out, input);
            }
        }
        "status" | "id" | "specifier_chain_id" | "max_workers" | "spare" | "idle_close_ms"
        | "call_timeout_ms" | "ready_timeout_ms" => {
            out.push_str(NUMBERS[usize::from(input.below(u8::MAX)) % NUMBERS.len()]);
        }
        "allow_private_networks" | "text_response" => {
            out.push_str(["true", "false", "null"][usize::from(input.below(3))]);
        }
        "start" | "tor" | "specifier" | "bundle" | "head" => {
            let kind = match key {
                "start" => 6,
                "tor" => 3,
                "specifier" => 5,
                "bundle" => 4,
                _ => 10,
            };
            typed_object(out, input, kind);
        }
        _ => push_string(out, input),
    }
}

fn typed_object(out: &mut String, input: &mut Input<'_>, kind: usize) {
    let fields = fields_of(kind);
    out.push('{');
    let mut first = true;
    // Bound: one pass per field of the struct.
    for field in fields {
        if input.below(3) == 0 {
            continue;
        }
        if !first {
            out.push(',');
        }
        first = false;
        let _ = write!(out, "\"{field}\":");
        push_typed(out, input, field);
    }
    out.push('}');
}

fn document(kind: usize, input: &mut Input<'_>) -> String {
    let fields = fields_of(kind);
    let mut out = String::new();
    if !fields.is_empty() && input.below(2) == 0 {
        typed_object(&mut out, input, kind);
        return damage(out, input);
    }
    if fields.is_empty() {
        if input.below(4) == 0 {
            push_value(&mut out, input, ENUM_NAMES, 2);
        } else if kind == 15 {
            let _ = write!(out, "{{\"{}\":", ENUM_NAMES[usize::from(input.below(7))]);
            push_value(&mut out, input, KEYS, 3);
            out.push('}');
        } else {
            let _ = write!(out, "\"{}\"", ENUM_NAMES[usize::from(input.below(7))]);
        }
    } else {
        out.push('{');
        // Bound: at most 9 members.
        for index in 0..input.below(10) {
            if index > 0 {
                out.push(',');
            }
            space(&mut out, input);
            push_key(&mut out, input, fields);
            out.push(':');
            push_value(&mut out, input, fields, 4);
        }
        out.push('}');
    }
    damage(out, input)
}

fn damage(text: String, input: &mut Input<'_>) -> String {
    let mut bytes = text.into_bytes();
    match input.below(16) {
        0 if !bytes.is_empty() => {
            let at = usize::from(input.byte()) % bytes.len();
            bytes.truncate(at);
        }
        1 if !bytes.is_empty() => {
            let at = usize::from(input.byte()) % bytes.len();
            bytes[at] = b" \"{}[]:,0a\\"[usize::from(input.below(11))];
        }
        2 => bytes.extend_from_slice(b" x"),
        _ => {}
    }
    String::from_utf8_lossy(&bytes).into_owned()
}

fn fields_of(kind: usize) -> &'static [&'static str] {
    use json::Decode;
    let fields = match kind {
        2 => wire::LogEntry::FIELDS,
        3 => wire::TorInit::FIELDS,
        4 => wire::WorkerSettings::FIELDS,
        5 => wire::SpecifierInit::FIELDS,
        6 => wire::WorkerStart::FIELDS,
        7 => wire::ReplacingInit::FIELDS,
        8 => wire::PoolInit::FIELDS,
        9 => wire::PoolGroup::FIELDS,
        10 => wire::RequestHead::FIELDS,
        11 => wire::ResponseHead::FIELDS,
        12 => wire::BufferedRequest::FIELDS,
        13 => wire::BufferedResponse::FIELDS,
        14 => wire::ProviderRequest::FIELDS,
        16 => wire::HttpProviderInit::FIELDS,
        17 => wire::RpcCall::FIELDS,
        18 => wire::Failure::FIELDS,
        20 => wire::NymInit::FIELDS,
        21 => wire::NoxInit::FIELDS,
        _ => None,
    };
    fields.unwrap_or_default()
}

fn same_document<N, O>(bytes: &[u8], counts: &mut Counts) -> Option<(N, O)>
where
    N: json::Decode + wire::Document,
    O: DeserializeOwned + Serialize,
{
    counts.documents += 1;
    let text = String::from_utf8_lossy(bytes);
    match (
        wire::parse::<N>(bytes, "case"),
        oracle::parse::<O>(bytes, "case"),
    ) {
        (Ok(new), Ok(old)) => {
            counts.accepted += 1;
            let rendered = wire::render(&new);
            let theirs = oracle::render(&old);
            same_text(&rendered, &theirs, &text);
            let again = wire::parse::<N>(&rendered, "case").expect("a render reads back");
            let old_again = oracle::parse::<O>(&theirs, "case").expect("a render reads back");
            same_text(&wire::render(&again), &oracle::render(&old_again), &text);
            Some((new, old))
        }
        (Err(new), Err(old)) => {
            counts.refused += 1;
            if new.message() != old && struct_array::<N>(bytes) {
                counts.struct_array += 1;
            } else if new.message() != old && repeats_key::<N>(bytes) {
                counts.repeated_key += 1;
            } else if new.message() != old && std::str::from_utf8(bytes).is_err() {
                counts.not_utf8 += 1;
            } else {
                assert_eq!(new.message(), old, "{text}");
            }
            None
        }
        (Err(_), Ok(_)) if repeats_key::<N>(bytes) => {
            counts.repeated_key += 1;
            None
        }
        (Err(_), Ok(_)) if struct_array::<N>(bytes) => {
            counts.struct_array += 1;
            None
        }
        (new, old) => panic!(
            "{text}: ours {:?}, serde_json {:?}",
            new.map(|_| ()).map_err(|e| e.message().to_owned()),
            old.map(|_| ())
        ),
    }
}

fn our_error<T: json::Decode>(bytes: &[u8]) -> Option<json::Error> {
    json::from_slice::<T>(bytes).err()
}

fn struct_array<T: json::Decode>(bytes: &[u8]) -> bool {
    our_error::<T>(bytes).is_some_and(|error| {
        error
            .to_string()
            .starts_with("invalid type: sequence, expected struct ")
    })
}

fn repeats_key<T: json::Decode>(bytes: &[u8]) -> bool {
    our_error::<T>(bytes).is_some_and(|error| error.repeated_key().is_some())
}

fn values(new: &wire::Value, old: &serde_json::Value, counts: &mut Counts) {
    counts.tagged += 1;
    match (wire::value(new), oracle::value(old)) {
        (Ok(a), Ok(b)) => {
            assert_eq!(format!("{a:?}"), format!("{b:?}"), "{old}");
            let ours = wire::render(&wire::value_json(&a));
            let theirs = oracle::render(&oracle::value_json(&b));
            assert_eq!(ours, theirs, "{old}");
        }
        (Err(a), Err(b)) => {
            counts.tagged_refused += 1;
            assert_eq!(a.message(), b.message, "{old}");
        }
        (a, b) => panic!("{old}: ours {a:?}, theirs {b:?}"),
    }
    match (wire::log_arg(new), oracle::log_arg(old)) {
        (Ok(a), Ok(b)) => {
            assert_eq!(format!("{a:?}"), format!("{b:?}"), "{old}");
            let ours = wire::render(&wire::log_arg_json(&a));
            let theirs = oracle::render(&oracle::log_arg_json(&b));
            assert_eq!(ours, theirs, "{old}");
        }
        (Err(a), Err(b)) => assert_eq!(a.message(), b.message, "{old}"),
        (a, b) => panic!("{old}: ours {a:?}, theirs {b:?}"),
    }
}

fn whole_value(bytes: &[u8], counts: &mut Counts) {
    let new = json::from_slice::<wire::Value>(bytes);
    let old = serde_json::from_slice::<serde_json::Value>(bytes);
    match (new, old) {
        (Ok(new), Ok(old)) => values(&new, &old, counts),
        (Err(_), Err(_)) => counts.value_refused += 1,
        (Err(error), Ok(_)) if error.repeated_key().is_some() => counts.repeated_key += 1,
        (new, old) => panic!(
            "{}: ours {:?}, serde_json {:?}",
            String::from_utf8_lossy(bytes),
            new.map(|_| ()),
            old.map(|_| ())
        ),
    }
}

fn inner_values(kind: usize, bytes: &[u8], counts: &mut Counts) {
    let Ok(new) = json::from_slice::<wire::Value>(bytes) else {
        return;
    };
    let Ok(old) = serde_json::from_slice::<serde_json::Value>(bytes) else {
        return;
    };
    let keys: &[&str] = match kind {
        2 => &["args"],
        4 | 5 => &["config"],
        10 | 14 | 17 => &["fields", "params"],
        _ => &[],
    };
    for key in keys {
        if let (Some(new), Some(old)) = (new.get(key), old.get(key)) {
            values(new, old, counts);
            if let (Some(new), Some(old)) = (new.as_array(), old.as_array()) {
                for (new, old) in new.iter().zip(old) {
                    values(new, old, counts);
                }
            }
        }
    }
}

fn kind_document(kind: usize, bytes: &[u8], counts: &mut Counts) {
    use oracle as o;
    match kind {
        0 => drop(same_document::<wire::Redirect, o::Redirect>(bytes, counts)),
        1 => drop(same_document::<wire::LogLevel, o::LogLevel>(bytes, counts)),
        2 => drop(same_document::<wire::LogEntry, o::LogEntry>(bytes, counts)),
        3 => drop(same_document::<wire::TorInit, o::TorInit>(bytes, counts)),
        4 => drop(same_document::<wire::WorkerSettings, o::WorkerSettings>(
            bytes, counts,
        )),
        5 => drop(same_document::<wire::SpecifierInit, o::SpecifierInit>(
            bytes, counts,
        )),
        6 => drop(same_document::<wire::WorkerStart, o::WorkerStart>(
            bytes, counts,
        )),
        7 => drop(same_document::<wire::ReplacingInit, o::ReplacingInit>(
            bytes, counts,
        )),
        8 => drop(same_document::<wire::PoolInit, o::PoolInit>(bytes, counts)),
        9 => drop(same_document::<wire::PoolGroup, o::PoolGroup>(
            bytes, counts,
        )),
        10 => drop(same_document::<wire::RequestHead, o::RequestHead>(
            bytes, counts,
        )),
        11 => drop(same_document::<wire::ResponseHead, o::ResponseHead>(
            bytes, counts,
        )),
        12 => buffered_request(bytes, counts),
        13 => drop(same_document::<wire::BufferedResponse, o::BufferedResponse>(bytes, counts)),
        14 => drop(same_document::<wire::ProviderRequest, o::ProviderRequest>(
            bytes, counts,
        )),
        15 => drop(same_document::<wire::ProviderResponse, o::ProviderResponse>(bytes, counts)),
        16 => drop(same_document::<wire::HttpProviderInit, o::HttpProviderInit>(bytes, counts)),
        17 => drop(same_document::<wire::RpcCall, o::RpcCall>(bytes, counts)),
        18 => drop(same_document::<wire::Failure, o::Failure>(bytes, counts)),
        19 => drop(same_document::<wire::NymCover, o::NymCover>(bytes, counts)),
        20 => drop(same_document::<wire::NymInit, o::NymInit>(bytes, counts)),
        _ => drop(same_document::<wire::NoxInit, o::NoxInit>(bytes, counts)),
    }
    inner_values(kind, bytes, counts);
    whole_value(bytes, counts);
}

fn buffered_request(bytes: &[u8], counts: &mut Counts) {
    let Some((new, old)) =
        same_document::<wire::BufferedRequest, oracle::BufferedRequest>(bytes, counts)
    else {
        return;
    };
    if let (Some(new), Some(old)) = (&new.body, &old.body) {
        base64(new.as_bytes(), counts);
        assert_eq!(new, old);
    }
}

fn body_of(request: anon_rpc::Request) -> Vec<u8> {
    let mut bytes = std::pin::pin!(request.body.bytes());
    let mut context = std::task::Context::from_waker(std::task::Waker::noop());
    match bytes.as_mut().poll(&mut context) {
        std::task::Poll::Ready(read) => read.expect("a whole body reads"),
        std::task::Poll::Pending => panic!("a whole body is ready at once"),
    }
}

fn wire_body(text: &str) -> Option<Vec<u8>> {
    let request = wire::BufferedRequest {
        head: wire::RequestHead {
            method: None,
            url: "https://example.org/".to_owned(),
            headers: None,
            redirect: None,
            fields: None,
        },
        body: Some(text.to_owned()),
        text: None,
        text_response: None,
    };
    match request.request() {
        Ok(request) => Some(body_of(request)),
        Err(error) => {
            assert_eq!(error.message(), "the request body is not base64");
            None
        }
    }
}

fn base64(text: &[u8], counts: &mut Counts) {
    counts.base64 += 1;
    let theirs = std::str::from_utf8(text).ok().and_then(oracle::decode_body);
    if let Ok(text) = std::str::from_utf8(text) {
        assert_eq!(wire_body(text), theirs, "{text}");
        let tagged = json::json!({ "bytes": text });
        let ours = wire::value(&tagged).ok();
        assert_eq!(ours.is_some(), theirs.is_some(), "{text}");
    }
    if theirs.is_none() {
        counts.base64_refused += 1;
    }
    let encoded = ct_base64::encode(text, ct_base64::Alphabet::Standard);
    assert_eq!(encoded, oracle::encode_body(text));
    let response = wire::BufferedResponse::new(&parts(), text);
    assert_eq!(response.body, encoded);
    assert_eq!(wire_body(&encoded).as_deref(), Some(text));
    assert_eq!(oracle::decode_body(&encoded).as_deref(), Some(text));
}

fn parts() -> anon_rpc::Parts {
    anon_rpc::Parts {
        status: 200,
        headers: anon_rpc::Headers::new(),
        url: String::new(),
    }
}

const DRAWN_NAMES: [&str; 4] = ["date", "x-a", "set-cookie", "vary"];
const DRAWN_VALUE_BYTES_MAX: usize = 24;

fn drawn_parts(body: &[u8]) -> anon_rpc::Parts {
    let mut headers = anon_rpc::Headers::new();
    for (index, value) in body.chunks(DRAWN_VALUE_BYTES_MAX).enumerate() {
        let name = DRAWN_NAMES[index % DRAWN_NAMES.len()];
        let _ = headers.append(name, value.to_vec());
    }
    let url = String::from_utf8_lossy(body.get(..DRAWN_VALUE_BYTES_MAX).unwrap_or(body));
    anon_rpc::Parts {
        status: 200,
        headers,
        url: url.into_owned(),
    }
}

fn views(body: &[u8], counts: &mut Counts) {
    let parts = drawn_parts(body);
    counts.view_headers += parts.headers.iter().count() as u64;
    for form in [wire::BodyForm::Base64, wire::BodyForm::Text] {
        let owned = wire::BufferedResponse::in_form(&parts, body.to_vec(), form);
        let view = wire::BufferedView::in_form(&parts, body.to_vec(), form);
        assert_eq!(
            wire::render(&view),
            wire::render(&owned),
            "a view renders as its response"
        );
    }
    let handle = u64::from(body.first().copied().unwrap_or(0));
    assert_eq!(
        wire::render(&wire::HeadView::new(&parts, handle)),
        wire::render(&wire::ResponseHead::new(&parts, handle)),
        "a head view renders as its head"
    );
}

fn crossed(response: &wire::BufferedResponse) -> Vec<u8> {
    let rendered = wire::render(response);
    assert_eq!(
        rendered.capacity(),
        wire::Document::room(response),
        "the writer grew"
    );
    let theirs = oracle::parse::<oracle::BufferedResponse>(&rendered, "case").unwrap();
    let ours = wire::parse::<wire::BufferedResponse>(&rendered, "case").unwrap();
    assert_eq!(&ours, response);
    assert_eq!(ours.text, theirs.text);
    assert_eq!(ours.body, theirs.body);
    match ours.text {
        Some(text) => {
            assert!(ours.body.is_empty(), "a text body leaves base64 empty");
            text.into_bytes()
        }
        None => wire_body(&ours.body).unwrap(),
    }
}

fn text_request(body: &[u8]) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(body).ok()?;
    let request = wire::BufferedRequest {
        head: wire::RequestHead {
            method: Some("POST".to_owned()),
            url: "https://example.org/".to_owned(),
            headers: None,
            redirect: None,
            fields: None,
        },
        body: None,
        text: Some(text.to_owned()),
        text_response: Some(true),
    };
    let rendered = wire::render(&request);
    let parsed = wire::parse::<wire::BufferedRequest>(&rendered, "case").unwrap();
    assert_eq!(parsed.response_form(), wire::BodyForm::Text);
    Some(body_of(parsed.request().unwrap()))
}

fn body_forms(body: &[u8], counts: &mut Counts) {
    let old = wire::BufferedResponse::new(&parts(), body);
    assert_eq!(
        wire::BufferedResponse::in_form(&parts(), body.to_vec(), wire::BodyForm::Base64),
        old
    );
    let new = wire::BufferedResponse::in_form(&parts(), body.to_vec(), wire::BodyForm::Text);
    assert!(old.text.is_none(), "the base64 form never carries text");
    assert_eq!(new.text.is_some(), std::str::from_utf8(body).is_ok());
    if new.text.is_some() {
        counts.text_bodies += 1;
    } else {
        counts.binary_bodies += 1;
        assert_eq!(new, old, "a body that isn't UTF-8 keeps the base64 form");
    }
    assert_eq!(crossed(&old), body);
    assert_eq!(crossed(&new), body);
    views(body, counts);
    if let Some(sent) = text_request(body) {
        assert_eq!(sent, body);
        assert_eq!(wire_body(&old.body).unwrap(), body);
    }
}

const TEXT_PIECES: &[&str] = &[
    "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":\"0x1\"}",
    "\u{feff}",
    "\u{0}",
    "\u{2028}",
    "\u{2029}",
    "\u{1f600}",
    "\u{e9}",
    "\u{7f}",
    "\u{1b}",
    "\"\\\n\t",
    "\u{fffd}",
    "\u{10ffff}",
];

const DAMAGE: &[&[u8]] = &[
    b"\xff",
    b"\xed\xa0\x80",
    b"\xed\xbf\xbf",
    b"\xc0\x80",
    b"\xe2\x80",
    b"\x80",
];

fn generated_body(data: &[u8]) -> Vec<u8> {
    let mut input = Input { data, at: 0 };
    let mut body = Vec::new();
    // Bound: at most 31 pieces.
    for _ in 0..input.below(32) {
        match input.below(8) {
            0 => body.extend_from_slice(DAMAGE[usize::from(input.byte()) % DAMAGE.len()]),
            1 => body.push(input.byte()),
            _ => body.extend_from_slice(
                TEXT_PIECES[usize::from(input.byte()) % TEXT_PIECES.len()].as_bytes(),
            ),
        }
    }
    if !body.is_empty() && input.below(4) == 0 {
        body.truncate(usize::from(input.byte()) % body.len());
    }
    body
}

fn same_text(ours: &[u8], theirs: &[u8], input: &str) {
    assert_eq!(
        String::from_utf8_lossy(ours),
        String::from_utf8_lossy(theirs),
        "{input}"
    );
}

const SYMBOLS: &[u8; 65] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/=";
const EDITS_MAX: u8 = 3;

fn near_base64(data: &[u8], counts: &mut Counts) {
    let mut input = Input { data, at: 0 };
    let len = usize::from(input.below(48));
    let raw: Vec<u8> = (0..len).map(|_| input.byte()).collect();
    let mut text = ct_base64::encode(&raw, ct_base64::Alphabet::Standard).into_bytes();
    // Bound: at most EDITS_MAX edits.
    for _ in 0..input.below(EDITS_MAX + 1) {
        let at = usize::from(input.byte()) % (text.len() + 1);
        let symbol = SYMBOLS[usize::from(input.byte()) % SYMBOLS.len()];
        match input.below(3) {
            0 if at < text.len() => text[at] = symbol,
            1 if at < text.len() => {
                text.remove(at);
            }
            _ => text.insert(at, symbol),
        }
    }
    base64(&text, counts);
}

pub fn self_test() {
    let quiet = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let document = br#"{"status":200,"headers":[["a","b"]],"url":"u","body":"aGk="}"#;
    let ours = wire::render(&wire::parse::<wire::BufferedResponse>(document, "case").unwrap());
    let theirs =
        oracle::render(&oracle::parse::<oracle::BufferedResponse>(document, "case").unwrap());
    same_text(&ours, &theirs, "the self-test document");
    let mut planted = ours.clone();
    planted.insert(1, b' ');
    let caught = std::panic::catch_unwind(|| same_text(&planted, &theirs, "a planted space"));
    assert!(caught.is_err(), "the comparator misses a planted space");
    let planted = String::from_utf8_lossy(&ours).replace("aGk=", "aGl=");
    let caught = std::panic::catch_unwind(|| same_text(planted.as_bytes(), &theirs, "a body"));
    std::panic::set_hook(quiet);
    assert!(caught.is_err(), "the comparator misses a changed body");
    let refused = wire::parse::<wire::TorInit>(br#"{"state_dir":1}"#, "case").unwrap_err();
    let theirs = oracle::parse::<oracle::TorInit>(br#"{"state_dir":1}"#, "case").unwrap_err();
    assert_eq!(refused.message(), theirs);
    assert_ne!(refused.message(), theirs.replace("column 14", "column 13"));
}

pub fn check(data: &[u8], counts: &mut Counts) {
    let Some((&mode, rest)) = data.split_first() else {
        return;
    };
    let kind = usize::from(mode >> 2) % KINDS;
    match mode & 3 {
        0 => kind_document(kind, rest, counts),
        3 if mode & 4 == 0 => {
            base64(rest, counts);
            body_forms(rest, counts);
        }
        3 => {
            near_base64(rest, counts);
            body_forms(&generated_body(rest), counts);
        }
        _ => {
            let text = document(kind, &mut Input { data: rest, at: 0 });
            kind_document(kind, text.as_bytes(), counts);
        }
    }
}
