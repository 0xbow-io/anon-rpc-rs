# anon-rpc-wire

`anon-rpc-wire` holds the JSON that crosses anon-rpc's native bindings, the C ABI and the Node add-on.

The crate's types are the reference codec. They read and write their JSON through `provisional-json` (`libs/json`), and bodies and bytes through `ct-base64` (`libs/ct`). Bodies and bytes are public, so the codec decodes them with `vartime_decode_in_place`, which takes and refuses the same texts as the constant-time decode in fewer instructions, and decodes a buffered body in its own allocation. The C ABI and the Node add-on parse and render every document through them. `cargo xtask generate` writes each other lane's codec from the catalog in `anon-rpc-catalog`.

The crate depends only on first-party crates: `anon-rpc`, `channel`, `ct-base64` and `provisional-json`. It builds `anon-rpc` without its default features. The `tor` feature turns on the Tor client of `anon-rpc` and the Tor start, which the C ABI and the Node add-on enable. Without it, a Tor start is `unsupported`.

## Reading and writing

- `render` sizes its buffer from the document it writes, through the `Document` trait, so a body of any size takes one allocation. A document's `room` is the length its keys and strings take, plus a fixed allowance for each number and value.
- A request's headers read through a decoder of their own, which reads each `[name, value]` pair without the general tuple reader's closure.
- A method that the Fetch standard normalizes matches in any letter case without an uppercase copy.

## Agreement with the serde codec

Until `provisional-json` replaced it, the crate read and wrote its documents with `serde_json` 1.0.157 and its bodies with `base64` 0.23.1. The codec writes the same bytes for every document and reads the same documents, with the same line and column in each refusal, except in three cases:

- A struct given as a JSON array is refused. `serde_json` read an array's elements as the struct's fields in order.
- An object that repeats a key is refused, in a document and in any value inside one. `serde_json` kept the last value of a repeated key in a value, and refused a repeated field.
- In a document that isn't UTF-8, both refuse, but the line and column can differ. The codec reports the first byte that isn't UTF-8, where `serde_json` reported the first fault it read up to.

## Checks

- `tests/conformance.rs` holds the types to the catalog's fields and variants, and runs the reference codec over the shared cases in `conformance/wire.json`.
- `tests/documents.rs` reads and renders the documents in `vectors/documents.json` and compares each answer with the one the `serde_json` codec gave: the rendered text, or the refusal's line and column. `fuzz/examples/vectors.rs` writes the file from the oracle.
- The workspace in `fuzz/` compares every document type, every tagged value inside one, and every body's Base64 with the `serde_json` codec as it stood before, kept in `fuzz/src/oracle`. It generates documents of each type and damages some. The three cases under "Agreement with the serde codec" are counted, not compared. `cargo run --release --example replay -- random=<count> [seed=<n>]` in `fuzz/` replays the corpus and random inputs, and `cargo +nightly fuzz run wire` runs libFuzzer.
- `tests/conversions.rs` runs the vectors in `vectors/conversions.json`: malformed documents, request heads and methods, buffered requests, deadlines and counts, default directories, and nesting.
- `tests/host.rs` runs the vectors in `vectors/host.json`: the rules in the "Host operations" section.
- `bench/` counts the codec's instructions, allocations and peak heap against the serde codec. The "Performance" section holds the method and the counts.

## Performance

`bench/` runs each workload through this codec and through the serde codec it replaced, kept in `fuzz/src/oracle`, and checks that both give the same answer. Given a workload, a side and a count, it runs only that, so `/usr/bin/time -l` can count retired instructions. With no arguments it prints allocations, peak heap and wall time. It builds with the repository's release profile, opt-level `z` with LTO and one codegen unit, and with the `o3` profile, which differs only in opt-level 3.

The workloads are the work the bindings do for one call:

- `head`: read a request head with four headers and build the request.
- `head-fields`: the same, with a `fields` map of three entries.
- `response`: write a response head with eight headers.
- `buffered-in`: read a buffered request with a body of 1,024 bytes and build the request.
- `buffered-out`: write a buffered response with a body of 4,096 bytes.
- `log`: write a log entry of four arguments.
- `value`: read a plain value, convert it, and write it back.

Instructions per call, Apple M5 Max, 2026-12-20, each the median of three counts over 20,000 calls, which agreed within 2%:

| Workload | This codec, z | serde, z | This codec, opt-level 3 | serde, opt-level 3 |
| --- | ---: | ---: | ---: | ---: |
| `head` | 17,822 | 18,607 | 12,223 | 13,584 |
| `head-fields` | 38,113 | 35,320 | 26,727 | 26,702 |
| `response` | 17,620 | 26,615 | 11,743 | 14,540 |
| `buffered-in` | 95,162 | 53,166 | 28,562 | 28,150 |
| `buffered-out` | 167,359 | 215,306 | 33,473 | 81,017 |
| `log` | 17,639 | 22,085 | 10,868 | 14,046 |
| `value` | 80,481 | 87,948 | 57,155 | 65,763 |

Allocations and peak heap bytes per call, the same at both profiles:

| Workload | This codec | serde |
| --- | ---: | ---: |
| `head` | 16 / 557 | 17 / 557 |
| `head-fields` | 35 / 1,465 | 35 / 2,673 |
| `response` | 19 / 1,093 | 21 / 1,439 |
| `buffered-in` | 18 / 2,744 | 19 / 2,746 |
| `buffered-out` | 20 / 11,999 | 24 / 23,709 |
| `log` | 15 / 867 | 19 / 2,169 |
| `value` | 85 / 3,849 | 107 / 8,893 |

The codec loses two workloads:

- `head-fields` takes 8% more instructions at `z`. At opt-level 3 it takes 0.1% more, inside the spread of the counts. `provisional-json` reads a small `Value` with more instructions than `serde_json` does.
- `buffered-in` takes 79% more at `z` and 1.5% more at opt-level 3. The constant-time decode of `ct-base64` takes more than twice the instructions of `base64` 0.23, and more still at `z`.

`head` and `buffered-in` keep the peak heap of the serde codec, which the strings that both keep set. In wall time, with a load average from 8 to 11, `head-fields` and `buffered-in` lose at both profiles. `head` at `z` falls inside the spread of the serde codec's runs.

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

- An operation is a call the host waits for or cancels. Cancelling wins over a result that arrives at the same time. The host gets the result once, the first time it asks. An operation whose task ends without a result, as when the task panics, finishes with `internal-error`. At most `WAITERS_MAX` callers (64) wait on one operation at once; the next one gets `queue-full`.
- A request body writer feeds a streamed request body. A write waits until the request takes its data, and an empty write sends nothing. After the fetch fails, a write reports that failure. Dropping the writer before it finishes fails the body.
- A response body returns its next nonempty chunk, or the end. A failure repeats on every later read. Cancelling fails a blocked or later read with `cancelled`. Reads that overlap take turns, and at most `WAITERS_MAX` wait for a turn; the next one gets `queue-full`.
- The operations wait and wake through the bounded queue of `channel` and their own waiter lists, so they run on any executor.
- A poisoned lock is taken as it is, because a panic reports `internal-error` and leaves the guarded state consistent.
