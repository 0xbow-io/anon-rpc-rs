# anon-rpc-catalog

`anon-rpc-catalog` holds the tables that `cargo xtask generate` renders each lane from. The crate depends on nothing, so the generator builds without the library.

## Error codes and failure details

`ERROR_CODES` lists the error codes of SPEC §12 as the specification spells them, in status order: the C ABI's status of a failure with `ERROR_CODES[i]` is `i + 1`.

`RESERVED_DETAIL_KEYS` lists the properties that a failed call's details (SPEC §8) never set on an error, because the error has its own. Every lane that turns details into properties skips them.

`TOR_EXIT_FAILURE_KINDS` lists the kinds of Tor failure, as a Tor worker reports them in a failed call's `torKind` detail (SPEC §8), that mean the call's stream failed on the way to the destination. They're Arti's `ErrorKind` names. The `anon-rpc` crate's vectors check that each one is a kind of the native Tor client, whose kind names `anon-rpc-tor` checks against vectors written from Arti's `ErrorKind`. A new `anonOptions.isolationKey` gets a new circuit, where the request can succeed. `RelayTooBusy` is an exit that ended the stream as hibernating or out of resources, which C tor retries on a new circuit. A destination that refused the connection (`RemoteConnectionRefused`) isn't in the list.

## Lost streams

`losses::LOSSES` lists the ways a call can lose its Tor stream, from a refusal before `CONNECTED` to a cut inside a chunk, with the code and the `torKind` that the call must fail with. The simulations of `anon-rpc` and `anon-rpc-tor-wasm` run every row, so the native and browser lanes report each loss alike.

## C ABI exports

`c_abi_exports` lists every export of the C ABI and is the single authority for its symbols. A test in `anon-rpc-c-abi` holds this table, the header and the built library's exported symbols equal. Each `CAbiExport` has a symbol starting with `anon_rpc_`, a call shape and an ownership rule.

Each `CallShape` value is one calling pattern:

| Shape | Arguments and results |
| --- | --- |
| `Version` | No arguments; returns a version number. |
| `Create` | No arguments; a new handle out. |
| `JsonCreate` | JSON in; a new handle out. |
| `HandleCreate` | A handle and JSON in; a new handle out. |
| `WorkerOperation` | A worker handle in; a new operation handle out. |
| `JsonOperation` | A handle and JSON in; a new operation handle out. |
| `FetchStart` | A worker handle, a JSON request head and a body in; an operation handle and, for a streamed body, a request body handle out. |
| `Wait` | An operation handle in; blocks, then returns its JSON result. |
| `BodyRead` | A body handle and a caller buffer in; blocks, then returns a count. |
| `BodyTryRead` | As `BodyRead`, but returns at once, with a flag that says whether it read. |
| `BodyWrite` | A request body handle and bytes in; blocks until they're taken. |
| `Handle` | A handle in; nothing out. |
| `Buffer` | A buffer that the library returned, in. |
| `Check` | A constructor's kind and JSON in; nothing out. |
| `QueueWait` | A queue handle, a token buffer with its capacity, and a timeout in; blocks until a token is posted, the queue ends or the timeout passes, then returns the count of tokens it took. |
| `Notify` | An operation or body handle, a queue handle and a token in; nothing out. |
| `Functions` | No arguments; returns the table of every other export. |

Each `Ownership` value says what the caller owns afterward. Any export with an error buffer also hands the caller that buffer.

| Ownership | The caller owns |
| --- | --- |
| `Borrows` | Nothing: the export borrows its arguments. |
| `CreatesHandles` | The new handles, which it frees with their kind's `_free`. |
| `ReturnsBuffer` | The JSON buffer, which it frees. A response head in the buffer also hands the caller its body handle. |
| `FreesHandle` | Nothing: the export frees the handle it's given. |
| `FreesBuffer` | Nothing: the export frees the buffer it's given. |

## The wire catalog

`wire::CATALOG` describes, once, every JSON document that crosses a native binding. `cargo xtask generate` renders each lane's types and codecs from it, and the `anon-rpc-wire` crate holds its serde types to it. The catalog defines each named type before any type that names it.

A named type is one of three kinds:

- A `Record` is a JSON object with fixed fields, named in `snake_case`. A decoder refuses unknown fields.
- An `Enum` is a string from a fixed set, each member spelled in lowercase.
- A `Union` is a recursive value. JSON scalars and arrays stand for themselves. Every JSON object is a tag: an object with one field, whose name says what its content is, so that no map key is reserved.

Each type's `Visibility` is `Public`, for applications, as part of each lane's public API, or `Binding`, for the bindings only, which includes the React Native module built on the Swift and Kotlin packages.

A field's `Presence` is one of four rules:

- `Required`: present, and not null.
- `Optional`: can be absent. An encoder omits it, and a decoder reads `null` as absent.
- `Nullable`: can be null. An encoder always writes it, and a decoder reads an absent field as `null`.
- `Undefinable`: can be absent, which differs from `null`, because absence is the JavaScript value `undefined`.

Among the field types (`Ty`), `U64` holds a handle or an ID: an integer below 2^53, which every lane's JSON numbers hold exactly. `F64` holds a finite number, fractions included, and an encoder refuses NaN and the infinities, which JSON can't carry. `Json` carries any JSON value as it is. `Pairs` holds `[[name, value], ...]` of strings: header fields in order, with repeats kept apart.

A union alternative's `Form` is its JSON form:

| Form | JSON |
| --- | --- |
| `Null`, `Bool`, `String` | `null`, a JSON boolean, a JSON string. |
| `Number` | A JSON number when it's finite; NaN, the infinities and negative zero are `{tag: "NaN"}`, `"Infinity"`, `"-Infinity"` or `"-0"`. |
| `List` | A JSON array of the union. |
| `Unit` | `{tag: true}`, which carries nothing. |
| `Bytes` | `{tag: base64}`. |
| `Buffer` | `{tag: base64}`, bytes that stand for a buffer rather than a view of one: an `ArrayBuffer` in JavaScript. |
| `Entries` | `{tag: [[key, value], ...]}`, values of the union in order. |
| `Text` | `{tag: string}`. |
| `Json` | `{tag: value}`, any JSON value carried as it is. |

`NULL_BODY_STATUSES` lists the Fetch standard's null body statuses from 200 on, the lowest status a response can have: a response with one of them has no body.
