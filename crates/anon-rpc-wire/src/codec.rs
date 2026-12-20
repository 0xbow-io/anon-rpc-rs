use json::{Decode, Encode, Parser, Writer, de};

use crate::{
    BufferedRequest, BufferedResponse, Failure, HttpProviderInit, LogEntry, LogLevel, PoolGroup,
    PoolInit, ProviderRequest, ProviderResponse, Redirect, ReplacingInit, RequestHead,
    ResponseHead, RpcCall, SpecifierInit, TorInit, WorkerSettings, WorkerStart,
};

fn built<T>(parser: &Parser<'_>, build: impl FnOnce() -> json::Result<T>) -> json::Result<T> {
    build().map_err(|error| de::fix(parser, error))
}

macro_rules! wire_struct {
    ($name:ident { $($index:literal => $field:ident: $kind:ident $key:literal),* $(,)? }) => {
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
                    Ok(Self { $($field: wire_struct!(@take $kind $field $key),)* })
                })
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
    (@take req $field:ident $key:literal) => { de::take($field, $key)? };
    (@take opt $field:ident $key:literal) => { $field.flatten() };
    (@take present $field:ident $key:literal) => { $field };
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
});

wire_struct!(RequestHead {
    0 => method: opt "method",
    1 => url: req "url",
    2 => headers: opt "headers",
    3 => redirect: opt "redirect",
    4 => fields: opt "fields",
});

wire_struct!(ResponseHead {
    0 => status: req "status",
    1 => headers: req "headers",
    2 => url: req "url",
    3 => body: req "body",
});

wire_struct!(BufferedRequest {
    0 => head: req "head",
    1 => body: opt "body",
});

wire_struct!(BufferedResponse {
    0 => status: req "status",
    1 => headers: req "headers",
    2 => url: req "url",
    3 => body: req "body",
});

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
