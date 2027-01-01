#[derive(Clone, Copy, Debug)]
pub enum Def {
    Record(Record),
    Enum(Enum),
    Union(Union),
}

impl Def {
    pub fn name(&self) -> &'static str {
        match self {
            Def::Record(record) => record.name,
            Def::Enum(enumeration) => enumeration.name,
            Def::Union(union) => union.name,
        }
    }

    pub fn visibility(&self) -> Visibility {
        match self {
            Def::Record(record) => record.visibility,
            Def::Enum(enumeration) => enumeration.visibility,
            Def::Union(union) => union.visibility,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Public,
    Binding,
}

#[derive(Clone, Copy, Debug)]
pub struct Record {
    pub name: &'static str,
    pub doc: &'static str,
    pub visibility: Visibility,
    pub fields: &'static [Field],
}

#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub name: &'static str,
    pub doc: &'static str,
    pub ty: Ty,
    pub presence: Presence,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Presence {
    Required,
    Optional,
    Nullable,
    Undefinable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    String,
    Bool,
    U16,
    U64,
    F64,
    Json,
    Pairs,
    List(&'static str),
    Named(&'static str),
}

#[derive(Clone, Copy, Debug)]
pub struct Enum {
    pub name: &'static str,
    pub doc: &'static str,
    pub visibility: Visibility,
    pub variants: &'static [EnumVariant],
}

#[derive(Clone, Copy, Debug)]
pub struct EnumVariant {
    pub name: &'static str,
    pub doc: &'static str,
}

#[derive(Clone, Copy, Debug)]
pub struct Union {
    pub name: &'static str,
    pub doc: &'static str,
    pub visibility: Visibility,
    pub variants: &'static [Variant],
}

#[derive(Clone, Copy, Debug)]
pub struct Variant {
    pub name: &'static str,
    pub doc: &'static str,
    pub form: Form,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    Null,
    Bool,
    String,
    Number(&'static str),
    List,
    Unit(&'static str),
    Bytes(&'static str),
    Buffer(&'static str),
    Entries(&'static str),
    Text(&'static str),
    Json(&'static str),
}

impl Form {
    pub fn tag(self) -> Option<&'static str> {
        match self {
            Form::Unit(tag)
            | Form::Bytes(tag)
            | Form::Buffer(tag)
            | Form::Entries(tag)
            | Form::Text(tag)
            | Form::Json(tag)
            | Form::Number(tag) => Some(tag),
            Form::Null | Form::Bool | Form::String | Form::List => None,
        }
    }
}

pub const CATALOG: &[Def] = &[
    Def::Enum(Enum {
        name: "Redirect",
        doc: "The redirect mode of a request, as in the Fetch standard.",
        visibility: Visibility::Public,
        variants: &[
            EnumVariant {
                name: "follow",
                doc: "Follow up to 20 redirects.",
            },
            EnumVariant {
                name: "manual",
                doc: "Return a redirect response as it is.",
            },
            EnumVariant {
                name: "error",
                doc: "Fail on a redirect with `network-error`.",
            },
        ],
    }),
    Def::Enum(Enum {
        name: "LogLevel",
        doc: "The severity of a log entry.",
        visibility: Visibility::Public,
        variants: &[
            EnumVariant {
                name: "debug",
                doc: "Detail useful only when debugging.",
            },
            EnumVariant {
                name: "info",
                doc: "Routine progress.",
            },
            EnumVariant {
                name: "warn",
                doc: "Something unexpected that the worker survived.",
            },
            EnumVariant {
                name: "error",
                doc: "A failure.",
            },
        ],
    }),
    Def::Union(Union {
        name: "AnonRpcValue",
        doc: "A plain value (SPEC §9.4), delivered to a worker as `anonRpcWorker.config` or as a forwarded fetch-init entry.",
        visibility: Visibility::Public,
        variants: &[
            Variant {
                name: "undefined",
                doc: "`undefined`.",
                form: Form::Unit("undefined"),
            },
            Variant {
                name: "null",
                doc: "`null`.",
                form: Form::Null,
            },
            Variant {
                name: "bool",
                doc: "A boolean.",
                form: Form::Bool,
            },
            Variant {
                name: "number",
                doc: "A number, delivered exactly: `NaN`, the infinities and `-0` included.",
                form: Form::Number("number"),
            },
            Variant {
                name: "string",
                doc: "A string.",
                form: Form::String,
            },
            Variant {
                name: "bytes",
                doc: "Bytes, delivered as a `Uint8Array`.",
                form: Form::Bytes("bytes"),
            },
            Variant {
                name: "arrayBuffer",
                doc: "Bytes, delivered as an `ArrayBuffer`.",
                form: Form::Buffer("arrayBuffer"),
            },
            Variant {
                name: "array",
                doc: "An array.",
                form: Form::List,
            },
            Variant {
                name: "map",
                doc: "Entries in insertion order, delivered as a plain object.",
                form: Form::Entries("map"),
            },
        ],
    }),
    Def::Union(Union {
        name: "LogArg",
        doc: "One logged value: the specification's `LogArg` (§13). An embedded worker writes the arguments, so they can contain request content.",
        visibility: Visibility::Public,
        variants: &[
            Variant {
                name: "string",
                doc: "A string.",
                form: Form::String,
            },
            Variant {
                name: "number",
                doc: "A number.",
                form: Form::Number("number"),
            },
            Variant {
                name: "bool",
                doc: "A boolean.",
                form: Form::Bool,
            },
            Variant {
                name: "null",
                doc: "`null`.",
                form: Form::Null,
            },
            Variant {
                name: "undefined",
                doc: "`undefined`.",
                form: Form::Unit("undefined"),
            },
            Variant {
                name: "bytes",
                doc: "A `Uint8Array`.",
                form: Form::Bytes("bytes"),
            },
            Variant {
                name: "array",
                doc: "An array.",
                form: Form::List,
            },
            Variant {
                name: "object",
                doc: "An object's properties, in order.",
                form: Form::Entries("object"),
            },
        ],
    }),
    Def::Record(Record {
        name: "LogEntry",
        doc: "One log entry of a worker.",
        visibility: Visibility::Public,
        fields: &[
            Field {
                name: "level",
                doc: "The entry's severity.",
                ty: Ty::Named("LogLevel"),
                presence: Presence::Required,
            },
            Field {
                name: "args",
                doc: "The logged values, in order.",
                ty: Ty::List("LogArg"),
                presence: Presence::Required,
            },
        ],
    }),
    Def::Record(Record {
        name: "TorInit",
        doc: "The configuration of `anon_rpc_worker_tor`.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "state_dir",
                doc: "Persistent state, such as the chosen guards; by default `anon-rpc/tor-state` under `data_root`.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            Field {
                name: "cache_dir",
                doc: "Directory material that can be downloaded again; by default `anon-rpc/tor-cache` under `cache_root`.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            DATA_ROOT,
            CACHE_ROOT,
        ],
    }),
    Def::Enum(Enum {
        name: "NymCover",
        doc: "How much cover traffic a Nym client sends while it is open.",
        visibility: Visibility::Public,
        variants: &[
            EnumVariant {
                name: "full",
                doc: "The rate the Nym network recommends, whether or not a call is running.",
            },
            EnumVariant {
                name: "reduced",
                doc: "A lower rate that saves battery and data, and hides less about when calls run.",
            },
        ],
    }),
    Def::Record(Record {
        name: "NymInit",
        doc: "The configuration of `anon_rpc_worker_nym`.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "state_dir",
                doc: "Persistent state, such as the chosen gateway; by default `anon-rpc/nym-state` under `data_root`.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            Field {
                name: "cache_dir",
                doc: "The verified network directory, which can be downloaded again; by default `anon-rpc/nym-cache` under `cache_root`.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            DATA_ROOT,
            CACHE_ROOT,
            MAX_CLIENTS,
            Field {
                name: "cover",
                doc: "How much cover traffic each client sends; `full` when absent.",
                ty: Ty::Named("NymCover"),
                presence: Presence::Optional,
            },
        ],
    }),
    Def::Record(Record {
        name: "NoxInit",
        doc: "The configuration of `anon_rpc_worker_nox`. Nox is a demo network: a testnet of few nodes that one team runs.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "state_dir",
                doc: "Persistent state; by default `anon-rpc/nox-state` under `data_root`.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            Field {
                name: "cache_dir",
                doc: "The network directory, which can be downloaded again; by default `anon-rpc/nox-cache` under `cache_root`.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            DATA_ROOT,
            CACHE_ROOT,
            MAX_CLIENTS,
        ],
    }),
    Def::Record(Record {
        name: "WorkerSettings",
        doc: "The settings of a worker started from bundle bytes, which only a browser lane runs.",
        visibility: Visibility::Binding,
        fields: &[CONFIG, STORAGE_DIR, DATA_ROOT, ALLOW_PRIVATE_NETWORKS],
    }),
    Def::Record(Record {
        name: "SpecifierInit",
        doc: "The configuration of a worker that reads its specifier contract, which only a browser lane runs.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "address",
                doc: "The specifier contract's address.",
                ty: Ty::String,
                presence: Presence::Required,
            },
            CONFIG,
            Field {
                name: "specifier_chain_id",
                doc: "The chain the specifier contract is published on; when present, the worker checks the provider's `eth_chainId` before reading it and fails with `protocol-error` on any other chain.",
                ty: Ty::U64,
                presence: Presence::Optional,
            },
            Field {
                name: "expected_worker_hash",
                doc: "The bundle hash the host requires, as `0x` and 64 hex digits; when present, the worker compares it with the specifier's `workerHash()` before fetching any bundle and fails with `protocol-error` when they differ.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            STORAGE_DIR,
            DATA_ROOT,
            ALLOW_PRIVATE_NETWORKS,
        ],
    }),
    Def::Record(Record {
        name: "WorkerStart",
        doc: "How a replacing worker or a pool starts each worker: exactly one of its fields, as the matching constructor takes it. A `direct` of false names no start.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "tor",
                doc: "Start each worker over a native Tor client, as `anon_rpc_worker_tor`.",
                ty: Ty::Named("TorInit"),
                presence: Presence::Optional,
            },
            Field {
                name: "specifier",
                doc: "Start each worker from its specifier contract, every one reading through one provider. A native build refuses it with `unsupported`.",
                ty: Ty::Named("SpecifierInit"),
                presence: Presence::Optional,
            },
            Field {
                name: "bundle",
                doc: "Start each worker from bundle bytes. A native build refuses it with `unsupported`.",
                ty: Ty::Named("WorkerSettings"),
                presence: Presence::Optional,
            },
            Field {
                name: "direct",
                doc: "When true, start each worker without Tor, as `anon_rpc_worker_direct` does, for tests: every call goes straight from this device.",
                ty: Ty::Bool,
                presence: Presence::Optional,
            },
            Field {
                name: "nym",
                doc: "Start each worker over a native Nym client, as `anon_rpc_worker_nym`.",
                ty: Ty::Named("NymInit"),
                presence: Presence::Optional,
            },
            Field {
                name: "nox",
                doc: "Start each worker over a native client of the Nox demo network, as `anon_rpc_worker_nox`.",
                ty: Ty::Named("NoxInit"),
                presence: Presence::Optional,
            },
        ],
    }),
    Def::Record(Record {
        name: "ReplacingInit",
        doc: "The configuration of `anon_rpc_worker_replacing`.",
        visibility: Visibility::Binding,
        fields: &[START, CALL_TIMEOUT_MS, READY_TIMEOUT_MS],
    }),
    Def::Record(Record {
        name: "PoolInit",
        doc: "The configuration of `anon_rpc_pool_new`.",
        visibility: Visibility::Binding,
        fields: &[
            START,
            Field {
                name: "max_workers",
                doc: "The most workers alive at once, over every group and every spare: a whole number, at least 1, or the call fails with `unsupported`.",
                ty: Ty::F64,
                presence: Presence::Required,
            },
            Field {
                name: "spare",
                doc: "How many workers to keep started for groups that have none: a whole number from 0 to `max_workers`, or the call fails with `unsupported`; 0 when absent.",
                ty: Ty::F64,
                presence: Presence::Optional,
            },
            IDLE_CLOSE_MS,
            CALL_TIMEOUT_MS,
            READY_TIMEOUT_MS,
        ],
    }),
    Def::Record(Record {
        name: "PoolGroup",
        doc: "The isolation group `anon_rpc_pool_group` returns.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "key",
                doc: "The group's name; one key identifies one group until it closes.",
                ty: Ty::String,
                presence: Presence::Required,
            },
            Field {
                name: "idle_close_ms",
                doc: "The pool's `idle_close_ms` in its place, for a group this call makes; checked as the pool's is.",
                ty: Ty::F64,
                presence: Presence::Optional,
            },
            Field {
                name: "call_timeout_ms",
                doc: "The pool's `call_timeout_ms` in its place, for a group this call makes; checked as the pool's is.",
                ty: Ty::F64,
                presence: Presence::Optional,
            },
        ],
    }),
    Def::Record(Record {
        name: "RequestHead",
        doc: "A request without its body.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "method",
                doc: "The request method; `GET` when absent. A method the Fetch standard normalizes becomes uppercase from any letter case, and CONNECT, TRACE, and TRACK are `unsupported` in any letter case.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            Field {
                name: "url",
                doc: "The request URL.",
                ty: Ty::String,
                presence: Presence::Required,
            },
            Field {
                name: "headers",
                doc: "The header fields in order, with repeats kept apart; none when absent.",
                ty: Ty::Pairs,
                presence: Presence::Optional,
            },
            Field {
                name: "redirect",
                doc: "The redirect mode; `follow` when absent.",
                ty: Ty::Named("Redirect"),
                presence: Presence::Optional,
            },
            Field {
                name: "fields",
                doc: "The forwarded fetch-init entries (SPEC §9.1), such as `anonOptions` (§9.3), a map delivered to a worker bundle as members of its `requestInit`; none when absent.",
                ty: Ty::Named("AnonRpcValue"),
                presence: Presence::Optional,
            },
        ],
    }),
    Def::Record(Record {
        name: "ResponseHead",
        doc: "A response once its headers arrive, with a handle to its body.",
        visibility: Visibility::Binding,
        fields: &[
            STATUS,
            RESPONSE_HEADERS,
            RESPONSE_URL,
            Field {
                name: "body",
                doc: "The response body's handle, which the caller frees.",
                ty: Ty::U64,
                presence: Presence::Required,
            },
        ],
    }),
    Def::Record(Record {
        name: "BufferedRequest",
        doc: "A whole request, as the React Native module hands it over from JavaScript.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "head",
                doc: "The request without its body.",
                ty: Ty::Named("RequestHead"),
                presence: Presence::Required,
            },
            Field {
                name: "body",
                doc: "The whole body, in base64; none when absent or when `text` holds it.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            Field {
                name: "text",
                doc: "The whole body as a string, which crosses as its UTF-8 bytes; none when absent or when `body` holds it. A request can't carry both.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            Field {
                name: "text_response",
                doc: "When true, a response body that is valid UTF-8 comes back in `text`, and any other body in `body`; false when absent.",
                ty: Ty::Bool,
                presence: Presence::Optional,
            },
        ],
    }),
    Def::Record(Record {
        name: "BufferedResponse",
        doc: "A whole response, as the React Native module hands it to JavaScript.",
        visibility: Visibility::Binding,
        fields: &[
            STATUS,
            RESPONSE_HEADERS,
            RESPONSE_URL,
            Field {
                name: "body",
                doc: "The whole body, in base64; empty when `text` holds it.",
                ty: Ty::String,
                presence: Presence::Required,
            },
            Field {
                name: "text",
                doc: "The whole body as a string, when the request set `text_response` and the body is valid UTF-8; none otherwise.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
        ],
    }),
    Def::Record(Record {
        name: "ProviderRequest",
        doc: "A worker's request to read its specifier through the caller's RPC provider.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "id",
                doc: "The id to answer the request with.",
                ty: Ty::U64,
                presence: Presence::Required,
            },
            METHOD,
            PARAMS,
        ],
    }),
    Def::Union(Union {
        name: "ProviderResponse",
        doc: "An RPC provider's answer to one request.",
        visibility: Visibility::Binding,
        variants: &[
            Variant {
                name: "result",
                doc: "The JSON-RPC result.",
                form: Form::Json("result"),
            },
            Variant {
                name: "error",
                doc: "Why the request failed, which fails the worker's read with `network-error`.",
                form: Form::Text("error"),
            },
        ],
    }),
    Def::Record(Record {
        name: "HttpProviderInit",
        doc: "The configuration of an RPC provider that posts JSON-RPC to a URL.",
        visibility: Visibility::Binding,
        fields: &[Field {
            name: "url",
            doc: "The JSON-RPC endpoint, reached over the plain network.",
            ty: Ty::String,
            presence: Presence::Required,
        }],
    }),
    Def::Record(Record {
        name: "RpcCall",
        doc: "One JSON-RPC request to an RPC provider.",
        visibility: Visibility::Binding,
        fields: &[METHOD, PARAMS],
    }),
    Def::Record(Record {
        name: "Failure",
        doc: "A failure: an error code of the specification (§12) and a diagnostic message.",
        visibility: Visibility::Binding,
        fields: &[
            Field {
                name: "code",
                doc: "The error code.",
                ty: Ty::String,
                presence: Presence::Required,
            },
            Field {
                name: "message",
                doc: "Diagnostic only; branch on the code.",
                ty: Ty::String,
                presence: Presence::Required,
            },
            Field {
                name: "worker_code",
                doc: "The code an embedded worker failed with, intact, when it gave one.",
                ty: Ty::String,
                presence: Presence::Optional,
            },
            Field {
                name: "details",
                doc: "The failure's other properties (§8), a plain object, such as `torKind`, `nymKind` or `noxKind`, when it has any.",
                ty: Ty::Named("AnonRpcValue"),
                presence: Presence::Optional,
            },
        ],
    }),
];

const CONFIG: Field = Field {
    name: "config",
    doc: "Delivered to the worker as `anonRpcWorker.config`; absent delivers `undefined`.",
    ty: Ty::Named("AnonRpcValue"),
    presence: Presence::Undefinable,
};

const STORAGE_DIR: Field = Field {
    name: "storage_dir",
    doc: "The directory the worker's storage lives in, scoped within it to the worker; by default `anon-rpc/worker-storage` under `data_root`.",
    ty: Ty::String,
    presence: Presence::Optional,
};

const DATA_ROOT: Field = Field {
    name: "data_root",
    doc: "The app's data directory, which anon-rpc keeps its files under; the platform's local data directory when absent.",
    ty: Ty::String,
    presence: Presence::Optional,
};

const CACHE_ROOT: Field = Field {
    name: "cache_root",
    doc: "The app's cache directory, which anon-rpc keeps its cache under; the platform's cache directory when absent.",
    ty: Ty::String,
    presence: Presence::Optional,
};

const MAX_CLIENTS: Field = Field {
    name: "max_clients",
    doc: "The most clients open at once, one for each isolation key: a whole number, at least 1, or the call fails with `unsupported`. At the limit a new key closes the client that has been idle longest. The network's own limit when absent.",
    ty: Ty::F64,
    presence: Presence::Optional,
};

const ALLOW_PRIVATE_NETWORKS: Field = Field {
    name: "allow_private_networks",
    doc: "Whether the `fetch` that the worker calls can reach loopback and private networks; false when absent.",
    ty: Ty::Bool,
    presence: Presence::Optional,
};

const START: Field = Field {
    name: "start",
    doc: "How each worker starts.",
    ty: Ty::Named("WorkerStart"),
    presence: Presence::Required,
};

const CALL_TIMEOUT_MS: Field = Field {
    name: "call_timeout_ms",
    doc: "Milliseconds, fractions included, a call can take once the worker is ready, to the end of its response body. A call with no response head by then fails with `timeout`, and without an isolation key it counts against the route; a body still open then fails with `timeout`. No deadline when absent, as a worker that is not replacing has none; a negative value fails with `unsupported`.",
    ty: Ty::F64,
    presence: Presence::Optional,
};

const READY_TIMEOUT_MS: Field = Field {
    name: "ready_timeout_ms",
    doc: "Milliseconds, fractions included, starting a worker and its `ready` together can take before the worker is closed and the calls waiting on it fail with `timeout`. No deadline when absent; a negative value fails with `unsupported`.",
    ty: Ty::F64,
    presence: Presence::Optional,
};

const IDLE_CLOSE_MS: Field = Field {
    name: "idle_close_ms",
    doc: "Milliseconds, fractions included, a group's worker can go with no call pending before it closes; no deadline when absent. A negative value fails with `unsupported`.",
    ty: Ty::F64,
    presence: Presence::Optional,
};

const STATUS: Field = Field {
    name: "status",
    doc: "The response status.",
    ty: Ty::U16,
    presence: Presence::Required,
};

const RESPONSE_HEADERS: Field = Field {
    name: "headers",
    doc: "The header fields in the order the server sent them, with repeats kept apart.",
    ty: Ty::Pairs,
    presence: Presence::Required,
};

const RESPONSE_URL: Field = Field {
    name: "url",
    doc: "The URL the response came from, after any followed redirects; the request's URL when none was followed.",
    ty: Ty::String,
    presence: Presence::Required,
};

const METHOD: Field = Field {
    name: "method",
    doc: "The JSON-RPC method.",
    ty: Ty::String,
    presence: Presence::Required,
};

const PARAMS: Field = Field {
    name: "params",
    doc: "The JSON-RPC params.",
    ty: Ty::Json,
    presence: Presence::Required,
};

pub const NULL_BODY_STATUSES: &[u16] = &[204, 205, 304];

pub fn def(name: &str) -> Option<&'static Def> {
    CATALOG.iter().find(|def| def.name() == name)
}
