use json::{Decode, Encode, Parser, Writer, de};

use crate::{
    BufferedRequest, BufferedResponse, BufferedView, Document, Failure, HeadView, HeaderList,
    HttpProviderInit, LogEntry, LogLevel, NoxInit, NymCover, NymInit, PoolGroup, PoolInit,
    ProviderRequest, ProviderResponse, Redirect, ReplacingInit, RequestHead, ResponseHead, RpcCall,
    SpecifierInit, TorInit, Value, WorkerSettings, WorkerStart,
};

fn built<T>(parser: &Parser<'_>, build: impl FnOnce() -> json::Result<T>) -> json::Result<T> {
    build().map_err(|error| de::fix(parser, error))
}

const PAIR: &str = "a tuple of size 2";
const NUMBER_ROOM: usize = 24;
const VALUE_ROOM: usize = 64;
const DOCUMENT_ROOM: usize = 128;

const WORD: usize = 8;
const ONES: u64 = u64::MAX / 255;
const HIGH: u64 = ONES << 7;
const LOW: u64 = !HIGH;
const UNICODE_ESCAPE_EXTRA: usize = 4;
const QUOTE: u64 = b'"' as u64;
const BACKSLASH: u64 = b'\\' as u64;

const fn zero_bytes(word: u64) -> u64 {
    !((word & LOW).wrapping_add(LOW) | word) & HIGH
}

const fn escapes_in(word: u64) -> (u32, u32) {
    let control = !((word & LOW).wrapping_add(ONES * 0x60) | word) & HIGH;
    let quote = zero_bytes(word ^ (ONES * QUOTE));
    let backslash = zero_bytes(word ^ (ONES * BACKSLASH));
    (
        (control | quote | backslash).count_ones(),
        control.count_ones(),
    )
}

fn unicode_escapes_in(bytes: &[u8]) -> usize {
    bytes
        .iter()
        .filter(|&&byte| byte < 0x20 && !matches!(byte, 0x08..=0x0A | 0x0C | 0x0D))
        .count()
}

fn escaped_room(text: &str) -> usize {
    let (words, rest) = text.as_bytes().as_chunks::<WORD>();
    let mut room = text.len().saturating_add(2);
    for word in words {
        let (escapes, controls) = escapes_in(u64::from_le_bytes(*word));
        room = room.saturating_add(escapes as usize);
        if controls != 0 {
            room = room.saturating_add(unicode_escapes_in(word) * UNICODE_ESCAPE_EXTRA);
        }
    }
    let escapes = rest
        .iter()
        .filter(|&&byte| matches!(byte, 0..=0x1F | b'"' | b'\\'))
        .count();
    room.saturating_add(escapes)
        .saturating_add(unicode_escapes_in(rest) * UNICODE_ESCAPE_EXTRA)
}

pub(crate) trait Room {
    fn room(&self) -> usize;
}

impl Room for String {
    fn room(&self) -> usize {
        self.len().saturating_add(2)
    }
}

impl Room for bool {
    fn room(&self) -> usize {
        5
    }
}

impl Room for u16 {
    fn room(&self) -> usize {
        5
    }
}

impl Room for u64 {
    fn room(&self) -> usize {
        NUMBER_ROOM
    }
}

impl Room for f64 {
    fn room(&self) -> usize {
        NUMBER_ROOM
    }
}

impl Room for Value {
    fn room(&self) -> usize {
        match self {
            Self::String(text) => Room::room(text),
            _ => VALUE_ROOM,
        }
    }
}

impl<T: Room> Room for Option<T> {
    fn room(&self) -> usize {
        self.as_ref().map_or(0, Room::room)
    }
}

impl<T: Room> Room for Vec<T> {
    fn room(&self) -> usize {
        self.iter().fold(2, |room, item| {
            room.saturating_add(Room::room(item)).saturating_add(1)
        })
    }
}

impl Room for (String, String) {
    fn room(&self) -> usize {
        Room::room(&self.0)
            .saturating_add(Room::room(&self.1))
            .saturating_add(3)
    }
}

impl Document for Value {
    fn room(&self) -> usize {
        DOCUMENT_ROOM.max(Room::room(self))
    }
}

pub(crate) struct Pairs(Vec<(String, String)>);

struct Pushed<'v>(&'v mut Vec<(String, String)>);

#[derive(Default)]
struct Pair {
    name: Option<String>,
    value: Option<String>,
}

impl<'a> de::Elements<'a> for Pair {
    #[inline]
    fn element(&mut self, parser: &mut Parser<'a>, index: usize) -> json::Result<()> {
        let text = de::decode_string(parser)?;
        if index == 0 {
            self.name = Some(text);
        } else {
            self.value = Some(text);
        }
        Ok(())
    }
}

impl<'a> de::Elements<'a> for Pushed<'_> {
    #[inline]
    fn element(&mut self, parser: &mut Parser<'a>, _: usize) -> json::Result<()> {
        let mut pair = Pair::default();
        de::decode_tuple_into(parser, PAIR, PAIR, 2, &mut pair)?;
        assert!(
            pair.name.is_some() && pair.value.is_some(),
            "decode_tuple_into reads both elements of a pair or fails"
        );
        match (pair.name, pair.value) {
            (Some(name), Some(value)) => self.0.push((name, value)),
            _ => return Err(json::Error::custom(PAIR)),
        }
        Ok(())
    }
}

impl Decode for Pairs {
    fn decode(parser: &mut Parser<'_>) -> json::Result<Self> {
        let mut pairs = Vec::new();
        de::decode_elements_into(parser, &mut Pushed(&mut pairs))?;
        Ok(Self(pairs))
    }
}

macro_rules! wire_encode {
    ($name:ty { $($field:ident: $kind:ident $key:literal),* $(,)? }) => {
        impl Room for $name {
            fn room(&self) -> usize {
                let mut room: usize = 2;
                $(room = room.saturating_add(wire_struct!(@room $kind $key (self.$field)));)*
                room
            }
        }

        impl Document for $name {
            fn room(&self) -> usize {
                Room::room(self)
            }
        }

        impl Encode for $name {
            fn encode(&self, writer: &mut Writer) {
                writer.begin_object();
                let mut first = true;
                $(wire_struct!(@put $kind writer first (self.$field) $key);)*
                writer.end_object();
            }
        }
    };
}

macro_rules! wire_struct {
    ($name:ident { $($index:literal => $field:ident: $kind:ident $key:literal $(via $via:ident)?),* $(,)? }) => {
        impl Decode for $name {
            const FIELDS: Option<&'static [&'static str]> = Some(&[$($key),*]);

            fn decode(parser: &mut Parser<'_>) -> json::Result<Self> {
                const FIELDS: &[&str] = &[$($key),*];
                const SHAPE: de::StructShape = de::StructShape {
                    expecting: concat!("struct ", stringify!($name)),
                    fields: FIELDS,
                    expected: FIELDS,
                    index: |key| FIELDS.iter().position(|name| *name == key),
                    deny_unknown_fields: true,
                };
                $(let mut $field = None;)*
                de::decode_struct(parser, &SHAPE, &mut |parser, index| {
                    match index {
                        $($index => $field = Some(Decode::decode(parser)?),)*
                        _ => {}
                    }
                    Ok(())
                })?;
                built(parser, || {
                    Ok(Self { $($field: wire_struct!(@take $kind $field $key $($via)?),)* })
                })
            }
        }

        wire_encode!($name { $($field: $kind $key),* });
    };
    (@take req $field:ident $key:literal Pairs) => { de::take::<Pairs>($field, $key)?.0 };
    (@take opt $field:ident $key:literal Pairs) => { $field.flatten().map(|pairs: Pairs| pairs.0) };
    (@take req $field:ident $key:literal) => { de::take($field, $key)? };
    (@take opt $field:ident $key:literal) => { $field.flatten() };
    (@take present $field:ident $key:literal) => { $field };
    (@take text $field:ident $key:literal) => { $field.flatten() };
    (@room text $key:literal $value:tt) => {
        $value.as_deref().map_or(0, |text| {
            escaped_room(text).saturating_add(concat!("\"", $key, "\":,").len())
        })
    };
    (@room $kind:ident $key:literal $value:tt) => {
        Room::room(&$value).saturating_add(concat!("\"", $key, "\":,").len())
    };
    (@put req $writer:ident $first:ident $value:tt $key:literal) => {
        $writer.quoted_key(&mut $first, concat!("\"", $key, "\":"));
        $value.encode($writer);
    };
    (@put $kind:ident $writer:ident $first:ident $value:tt $key:literal) => {
        if let Some(value) = &$value {
            $writer.quoted_key(&mut $first, concat!("\"", $key, "\":"));
            value.encode($writer);
        }
    };
}

macro_rules! wire_unit_enum {
    ($name:ident { $($index:literal => $variant:ident $key:literal),* $(,)? }) => {
        impl Decode for $name {
            fn decode(parser: &mut Parser<'_>) -> json::Result<Self> {
                const VARIANTS: &[&str] = &[$($key),*];
                let names = de::Names {
                    variants: VARIANTS,
                    index: |key| VARIANTS.iter().position(|name| *name == key),
                };
                match de::decode_unit_variant(parser, names)? {
                    $($index => Ok(Self::$variant),)*
                    index => Err(json::Error::custom(format_args!("variant index {index}"))),
                }
            }
        }

        impl Room for $name {
            fn room(&self) -> usize {
                8
            }
        }

        impl Document for $name {
            fn room(&self) -> usize {
                8
            }
        }

        impl Encode for $name {
            fn encode(&self, writer: &mut Writer) {
                writer.raw(match self {
                    $(Self::$variant => concat!("\"", $key, "\""),)*
                });
            }
        }
    };
}

wire_unit_enum!(Redirect {
    0 => Follow "follow",
    1 => Manual "manual",
    2 => Error "error",
});

wire_unit_enum!(LogLevel {
    0 => Debug "debug",
    1 => Info "info",
    2 => Warn "warn",
    3 => Error "error",
});

wire_struct!(LogEntry {
    0 => level: req "level",
    1 => args: req "args",
});

wire_struct!(TorInit {
    0 => state_dir: opt "state_dir",
    1 => cache_dir: opt "cache_dir",
    2 => data_root: opt "data_root",
    3 => cache_root: opt "cache_root",
});

wire_unit_enum!(NymCover {
    0 => Full "full",
    1 => Reduced "reduced",
});

wire_struct!(NymInit {
    0 => state_dir: opt "state_dir",
    1 => cache_dir: opt "cache_dir",
    2 => data_root: opt "data_root",
    3 => cache_root: opt "cache_root",
    4 => max_clients: opt "max_clients",
    5 => cover: opt "cover",
});

wire_struct!(NoxInit {
    0 => state_dir: opt "state_dir",
    1 => cache_dir: opt "cache_dir",
    2 => data_root: opt "data_root",
    3 => cache_root: opt "cache_root",
    4 => max_clients: opt "max_clients",
});

wire_struct!(WorkerSettings {
    0 => config: present "config",
    1 => storage_dir: opt "storage_dir",
    2 => data_root: opt "data_root",
    3 => allow_private_networks: opt "allow_private_networks",
});

wire_struct!(SpecifierInit {
    0 => address: req "address",
    1 => config: present "config",
    2 => specifier_chain_id: opt "specifier_chain_id",
    3 => expected_worker_hash: opt "expected_worker_hash",
    4 => storage_dir: opt "storage_dir",
    5 => data_root: opt "data_root",
    6 => allow_private_networks: opt "allow_private_networks",
});

wire_struct!(WorkerStart {
    0 => tor: opt "tor",
    1 => specifier: opt "specifier",
    2 => bundle: opt "bundle",
    3 => direct: opt "direct",
    4 => nym: opt "nym",
    5 => nox: opt "nox",
});

wire_struct!(ReplacingInit {
    0 => start: req "start",
    1 => call_timeout_ms: opt "call_timeout_ms",
    2 => ready_timeout_ms: opt "ready_timeout_ms",
});

wire_struct!(PoolInit {
    0 => start: req "start",
    1 => max_workers: req "max_workers",
    2 => spare: opt "spare",
    3 => idle_close_ms: opt "idle_close_ms",
    4 => call_timeout_ms: opt "call_timeout_ms",
    5 => ready_timeout_ms: opt "ready_timeout_ms",
});

wire_struct!(PoolGroup {
    0 => key: req "key",
    1 => idle_close_ms: opt "idle_close_ms",
    2 => call_timeout_ms: opt "call_timeout_ms",
});

wire_struct!(RequestHead {
    0 => method: opt "method",
    1 => url: req "url",
    2 => headers: opt "headers" via Pairs,
    3 => redirect: opt "redirect",
    4 => fields: opt "fields",
});

wire_struct!(ResponseHead {
    0 => status: req "status",
    1 => headers: req "headers" via Pairs,
    2 => url: req "url",
    3 => body: req "body",
});

wire_struct!(BufferedRequest {
    0 => head: req "head",
    1 => body: opt "body",
    2 => text: opt "text",
    3 => text_response: opt "text_response",
});

wire_struct!(BufferedResponse {
    0 => status: req "status",
    1 => headers: req "headers" via Pairs,
    2 => url: req "url",
    3 => body: req "body",
    4 => text: text "text",
});

wire_encode!(BufferedView<'_> {
    status: req "status",
    headers: req "headers",
    url: req "url",
    body: req "body",
    text: text "text",
});

wire_encode!(HeadView<'_> {
    status: req "status",
    headers: req "headers",
    url: req "url",
    body: req "body",
});

impl Room for &str {
    fn room(&self) -> usize {
        self.len().saturating_add(2)
    }
}

impl Room for HeaderList<'_> {
    fn room(&self) -> usize {
        self.0.iter().fold(2, |room, (name, value)| {
            room.saturating_add(name.len())
                .saturating_add(value.len())
                .saturating_add(8)
        })
    }
}

impl Encode for HeaderList<'_> {
    fn encode(&self, writer: &mut Writer) {
        writer.begin_array();
        let mut first = true;
        for (name, value) in self.0.iter() {
            writer.element(&mut first);
            writer.begin_array();
            writer.str(name);
            writer.raw(",");
            writer.str(&String::from_utf8_lossy(value));
            writer.end_array();
        }
        writer.end_array();
    }
}

wire_struct!(ProviderRequest {
    0 => id: req "id",
    1 => method: req "method",
    2 => params: req "params",
});

wire_struct!(HttpProviderInit {
    0 => url: req "url",
});

wire_struct!(RpcCall {
    0 => method: req "method",
    1 => params: req "params",
});

wire_struct!(Failure {
    0 => code: req "code",
    1 => message: req "message",
    2 => worker_code: opt "worker_code",
    3 => details: opt "details",
});

const RESPONSE_VARIANTS: &[&str] = &["result", "error"];

const RESPONSE_SHAPE: de::ExternalShape = de::ExternalShape {
    variants: RESPONSE_VARIANTS,
    index: |key| RESPONSE_VARIANTS.iter().position(|name| *name == key),
};

impl Decode for ProviderResponse {
    fn decode(parser: &mut Parser<'_>) -> json::Result<Self> {
        let mut out = None;
        de::decode_external(parser, &RESPONSE_SHAPE, &mut |parser, index, present| {
            if !present {
                return Err(de::bare_variant("newtype variant"));
            }
            out = Some(if index == 0 {
                Self::Result(Decode::decode(parser)?)
            } else {
                Self::Error(Decode::decode(parser)?)
            });
            Ok(())
        })?;
        out.ok_or_else(|| json::Error::custom("a provider response names no variant"))
    }
}

impl Document for ProviderResponse {
    fn room(&self) -> usize {
        match self {
            Self::Result(result) => Room::room(result),
            Self::Error(message) => Room::room(message),
        }
        .saturating_add(12)
    }
}

impl Encode for ProviderResponse {
    fn encode(&self, writer: &mut Writer) {
        writer.begin_object();
        let mut first = true;
        match self {
            Self::Result(result) => {
                writer.quoted_key(&mut first, "\"result\":");
                result.encode(writer);
            }
            Self::Error(message) => {
                writer.quoted_key(&mut first, "\"error\":");
                message.encode(writer);
            }
        }
        writer.end_object();
    }
}
