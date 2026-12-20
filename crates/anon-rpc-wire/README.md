# anon-rpc-wire

`anon-rpc-wire` holds the JSON that crosses anon-rpc's native bindings, the C ABI and the Node add-on.

The crate's serde types are the reference codec. The C ABI and the Node add-on parse and render every document through them. `cargo xtask generate` writes each other lane's codec from the catalog in `anon-rpc-catalog`.

## Checks

- `tests/conformance.rs` holds the serde types to the catalog's fields and variants, and runs the reference codec over the shared cases in `conformance/wire.json`.
- `tests/conversions.rs` runs the vectors in `vectors/conversions.json`: malformed documents, request heads and methods, buffered requests, deadlines and counts, default directories, and nesting.
- `tests/host.rs` runs the vectors in `vectors/host.json`: the rules in the "Host operations" section.

## Errors

A `WireError` carries an error code and a diagnostic message. The message of a malformed document reports the position of the fault. It never contains the input, which can carry credentials.

## Tagged values

A plain value (`AnonRpcValue`) and a log argument (`LogArg`) are JSON scalars and arrays, which stand for themselves, or an object with exactly one tag:

| Tag | Value | Log argument |
| --- | --- | --- |
| `{"undefined": true}` | `undefined` | `undefined` |
| `{"number": name}` | `NaN`, `Infinity`, `-Infinity` or `-0` | the same |
| `{"bytes": base64}` | a `Uint8Array` | a `Uint8Array` |
| `{"arrayBuffer": base64}` | an `ArrayBuffer` | refused |
| `{"map": [[key, value], ...]}` | a map, in insertion order | refused |
| `{"object": [[key, value], ...]}` | refused | an object's properties, in order |

The codec writes a number as a JSON number when it's finite and not `-0`, and as a `number` tag otherwise. A value nested deeper than `NESTING_MAX` arrays and maps is `unsupported`, as SPEC.md §9.4 allows.

## Requests

- A request's `method` follows the Fetch standard's `fetch`. A method the standard normalizes becomes uppercase in any letter case. CONNECT, TRACE and TRACK are `unsupported` in any letter case. Every other method stays as sent.
- A request head's `fields` must be a `map` plain value. The fields reach the worker as the request's `RequestFields` extension.
- A buffered request, as the React Native module hands it over, carries its head and its body in base64.
- Headers cross as `[name, value]` pairs, in order, with repeats kept apart.

## Deadlines and counts

The library checks deadlines and counts once, here, for every binding:

- A deadline in milliseconds is finite and not negative, and keeps its fraction.
- `max_workers` is a whole number from 1 to `u32::MAX`, and `spare` a whole number from 0 to `u32::MAX`.
- A group's `idle_close_ms` replaces the pool's.

## Directories

A Tor directory left out goes inside the `anon-rpc` directory under its root: the state directory under `data_root` and the cache directory under `cache_root`. A worker's storage directory left out goes under `data_root` the same way. Without a root, each goes under the platform's matching directory.

## Starts

A worker start holds exactly one form: Tor, specifier, or bundle. `bundle` holds the bytes of a bundle start and is empty for any other form. A specifier start reads through the provider.

## Host operations

The `host` module holds the operations both native bindings run for a host. Each binding brings its runtime. These types own none and never block.

- An operation is a call the host waits for or cancels. Cancelling wins over a result that arrives at the same time. The host gets the result once, the first time it asks. An operation whose task ends without a result, as when the task panics, finishes with `internal-error`.
- A request body writer feeds a streamed request body. A write waits until the request takes its data, and an empty write sends nothing. After the fetch fails, a write reports that failure. Dropping the writer before it finishes fails the body.
- A response body returns its next nonempty chunk, or the end. A failure repeats on every later read. Cancelling fails a blocked or later read with `cancelled`.
- A poisoned lock is taken as it is, because a panic reports `internal-error` and leaves the guarded state consistent.
