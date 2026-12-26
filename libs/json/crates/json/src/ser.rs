use crate::number::{self, Number};
use crate::scan;

pub trait Encode {
    fn encode(&self, writer: &mut Writer);

    fn encode_value(&self) -> crate::Value {
        let mut writer = Writer::recording();
        self.encode(&mut writer);
        writer.into_value()
    }
}

const WRITER_ROOM_MAX: usize = 1 << 20;

#[derive(Debug, Default)]
pub struct Writer {
    out: String,
    floats: Option<Vec<(usize, f64)>>,
}

const UU: u8 = b'u';
const BB: u8 = b'b';
const TT: u8 = b't';
const NN: u8 = b'n';
const FF: u8 = b'f';
const RR: u8 = b'r';
const QU: u8 = b'"';
const BS: u8 = b'\\';
const __: u8 = 0;
#[rustfmt::skip]
const ESCAPE: [u8; 256] = [
    UU, UU, UU, UU, UU, UU, UU, UU, BB, TT, NN, UU, FF, RR, UU, UU,
    UU, UU, UU, UU, UU, UU, UU, UU, UU, UU, UU, UU, UU, UU, UU, UU,
    __, __, QU, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, BS, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
    __, __, __, __, __, __, __, __, __, __, __, __, __, __, __, __,
];

#[inline]
pub(crate) fn escape_of(byte: u8) -> u8 {
    match ESCAPE.get(usize::from(byte)) {
        Some(&escape) => escape,
        None => 0,
    }
}

#[inline]
fn next_escape(bytes: &[u8], from: usize) -> Option<(usize, u8)> {
    let at = scan::escape_at(bytes, from);
    bytes.get(at).map(|&byte| (at, byte))
}

impl Writer {
    #[must_use]
    pub fn new() -> Self {
        Self {
            out: String::with_capacity(512),
            floats: None,
        }
    }

    pub(crate) fn recording() -> Self {
        Self {
            out: String::with_capacity(512),
            floats: Some(Vec::new()),
        }
    }

    pub(crate) fn into_value(self) -> crate::Value {
        let floats = self.floats.unwrap_or_default();
        crate::value::decode_written(&self.out, &floats)
    }

    fn record(&mut self, value: f64) {
        if let Some(floats) = &mut self.floats {
            floats.push((self.out.len(), value));
        }
    }

    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            out: String::with_capacity(capacity.min(WRITER_ROOM_MAX)),
            floats: None,
        }
    }

    #[must_use]
    pub fn reusing(mut room: String) -> Self {
        room.clear();
        Self {
            out: room,
            floats: None,
        }
    }

    #[must_use]
    pub fn into_string(self) -> String {
        self.out
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.out
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.out.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.out.is_empty()
    }

    pub fn truncate(&mut self, len: usize) {
        self.out.truncate(len);
        if let Some(floats) = &mut self.floats {
            floats.retain(|&(at, _)| at < len);
        }
    }

    pub fn null(&mut self) {
        self.out.push_str("null");
    }

    pub fn bool(&mut self, value: bool) {
        self.out.push_str(if value { "true" } else { "false" });
    }

    pub fn u64(&mut self, value: u64) {
        number::write_u64(&mut self.out, value);
    }

    pub fn i64(&mut self, value: i64) {
        number::write_i64(&mut self.out, value);
    }

    pub fn f64(&mut self, value: f64) {
        if value.is_finite() {
            self.record(value);
            number::write_finite_f64(&mut self.out, value);
        } else {
            self.null();
        }
    }

    pub(crate) fn f32(&mut self, value: f32) {
        if value.is_finite() {
            self.record(f64::from(value));
            number::write_finite_f32(&mut self.out, value);
        } else {
            self.null();
        }
    }

    pub fn number(&mut self, value: &Number) {
        if value.is_f64()
            && let Some(float) = value.as_f64()
        {
            self.record(float);
        }
        value.write(&mut self.out);
    }

    pub fn raw(&mut self, json: &str) {
        self.out.push_str(json);
    }

    pub fn str(&mut self, value: &str) {
        self.out.reserve(value.len() + 2);
        self.out.push('"');
        match next_escape(value.as_bytes(), 0) {
            None => self.out.push_str(value),
            Some(first) => self.escaped(value, first),
        }
        self.out.push('"');
    }

    fn escaped(&mut self, value: &str, mut found: (usize, u8)) {
        let mut run = 0;
        // Bound: each pass writes one escape past the last, so the string bounds the loop.
        loop {
            let (index, byte) = found;
            if run < index {
                let part = value.get(run..index);
                assert!(
                    part.is_some(),
                    "an escape stops at an ASCII byte of the string"
                );
                self.out.push_str(part.unwrap_or_default());
            }
            self.escape(byte, escape_of(byte));
            run = index + 1;
            match next_escape(value.as_bytes(), run) {
                Some(next) => found = next,
                None => break,
            }
        }
        self.out.push_str(value.get(run..).unwrap_or_default());
    }

    #[inline]
    fn escape(&mut self, byte: u8, escape: u8) {
        if escape == b'u' {
            return self.unicode_escape(byte);
        }
        #[cfg(target_arch = "wasm32")]
        self.out.push_str(short_escape(escape));
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.out.push(char::from(BS));
            self.out.push(char::from(escape));
        }
    }

    #[cold]
    fn unicode_escape(&mut self, byte: u8) {
        self.out.push_str("\\u00");
        for nibble in [byte >> 4, byte & 0xF] {
            self.out
                .push(char::from(ct_hex::digit(nibble, ct_hex::Case::Lower)));
        }
    }

    pub fn begin_object(&mut self) {
        self.out.push('{');
    }

    pub fn quoted_key(&mut self, first: &mut bool, quoted: &str) {
        if !std::mem::take(first) {
            self.out.push(',');
        }
        self.out.push_str(quoted);
    }

    pub fn key(&mut self, first: &mut bool, key: &str) {
        if !std::mem::take(first) {
            self.out.push(',');
        }
        self.str(key);
        self.out.push(':');
    }

    pub fn end_object(&mut self) {
        self.out.push('}');
    }

    pub fn begin_tagged(&mut self, tag: &str, name: &str) {
        self.out.push('{');
        self.str(tag);
        self.out.push(':');
        self.str(name);
    }

    pub fn splice_tagged(&mut self, mark: usize) {
        if self.out.get(mark..) == Some("{}") {
            self.out.truncate(mark);
            self.out.push('}');
        } else if self.out.get(mark..=mark) == Some("{") {
            self.out.replace_range(mark..=mark, ",");
        }
    }

    pub fn splice_flat(&mut self, mark: usize, first: &mut bool) {
        if matches!(self.out.get(mark..), Some("{}" | "null")) {
            self.out.truncate(mark);
            return;
        }
        if self.out.get(mark..=mark) != Some("{") || !self.out.ends_with('}') {
            return;
        }
        self.out.pop();
        if std::mem::take(first) {
            self.out.remove(mark);
        } else {
            self.out.replace_range(mark..=mark, ",");
        }
    }

    pub fn begin_array(&mut self) {
        self.out.push('[');
    }

    pub fn element(&mut self, first: &mut bool) {
        if !std::mem::take(first) {
            self.out.push(',');
        }
    }

    pub fn end_array(&mut self) {
        self.out.push(']');
    }
}

#[must_use]
pub fn pretty(compact: &str) -> String {
    let bytes = compact.as_bytes();
    let mut out = String::with_capacity(compact.len() * 2);
    let mut depth = 0_usize;
    let mut index = 0;
    let newline = |out: &mut String, depth: usize| {
        out.push('\n');
        for _ in 0..depth {
            out.push_str("  ");
        }
    };
    // Bound: each pass moves at least one byte through `compact`.
    while let Some(&byte) = bytes.get(index) {
        match byte {
            b'"' => {
                let start = index;
                index += 1;
                // Bound: each pass moves at least one byte through the string.
                while let Some(&inner) = bytes.get(index) {
                    match inner {
                        b'\\' => index += 2,
                        b'"' => {
                            index += 1;
                            break;
                        }
                        _ => index += 1,
                    }
                }
                out.push_str(
                    compact
                        .get(start..index.min(bytes.len()))
                        .unwrap_or_default(),
                );
                continue;
            }
            b'{' | b'[' => {
                let close = if byte == b'{' { b'}' } else { b']' };
                if bytes.get(index + 1) == Some(&close) {
                    out.push(char::from(byte));
                    out.push(char::from(close));
                    index += 2;
                    continue;
                }
                out.push(char::from(byte));
                depth += 1;
                newline(&mut out, depth);
            }
            b'}' | b']' => {
                depth = depth.saturating_sub(1);
                newline(&mut out, depth);
                out.push(char::from(byte));
            }
            b',' => {
                out.push(',');
                newline(&mut out, depth);
            }
            b':' => out.push_str(": "),
            _ => out.push(char::from(byte)),
        }
        index += 1;
    }
    out
}

#[cfg_attr(
    not(any(target_arch = "wasm32", kani)),
    expect(
        dead_code,
        reason = "only wasm32's writer and the Kani harness call it"
    )
)]
#[inline]
pub(crate) const fn short_escape(escape: u8) -> &'static str {
    match escape {
        b'"' => "\\\"",
        b'\\' => "\\\\",
        b'n' => "\\n",
        b't' => "\\t",
        b'r' => "\\r",
        b'b' => "\\b",
        _ => "\\f",
    }
}

#[cfg(kani)]
mod proofs;
