# anon-rpc-wire

`anon-rpc-wire` holds the JSON that crosses anon-rpc's native bindings, the C ABI and the Node add-on.

The crate's types are the reference codec. They read and write their JSON through `provisional-json` (`libs/json`), and bodies and bytes through `ct-base64` (`libs/ct`). Bodies and bytes are public, so the codec decodes them with `vartime_decode_in_place`, which takes and refuses the same texts as the constant-time decode in fewer instructions, and decodes a buffered body in its own allocation. The C ABI and the Node add-on parse and render every document through them. `cargo xtask generate` writes each other lane's codec from the catalog in `anon-rpc-catalog`.

The crate depends only on first-party crates: `anon-rpc`, `channel`, `ct-base64` and `provisional-json`. It builds `anon-rpc` without its default features. The `tor` feature turns on the Tor client of `anon-rpc` and the Tor start, which the C ABI and the Node add-on enable. Without it, a Tor start is `unsupported`.

## Buffered bodies

A buffered request or response carries its whole body, for a host that can't stream it, such as the React Native module. A body crosses in one of two forms:

- **Text:** the request's `text`, or the response's `text` when the request set `text_response` and the body is valid UTF-8. The string crosses as its UTF-8 bytes, so a byte order mark, NUL and U+2028 survive, and the host reads it without a pass over each byte. JSON can't hold a lone surrogate, so a request whose text has one is refused.
- **Base64:** `body`, for every other body. A response that carries text leaves `body` empty.

A caller that doesn't set `text_response` gets every response body in base64. `BufferedResponse::in_form` checks the body with `String::from_utf8`, which keeps the body's allocation. A word-at-a-time count of the text's escapes sizes the document, so the writer never grows its buffer.

## Reading and writing

- `render` sizes its buffer from the document it writes, through the `Document` trait, so a body of any size takes one allocation. A document's `room` is the length its keys and strings take, plus a fixed allowance for each number and value.
- The C ABI and the Node add-on write a response from its parts, through `HeadView` and `BufferedView`, which borrow the headers and the URL, so a header is copied only into the document. With the 14 headers that `ethereum-rpc.publicnode.com` sends, a buffered C ABI call takes about 17,000 fewer instructions than when it built a `BufferedResponse` first. The fuzz target checks that each view writes the same bytes as the document it stands for.
- A request's headers read through a decoder of their own, which reads each `[name, value]` pair without the general tuple reader's closure.
- A method that the Fetch standard normalizes matches in any letter case without an uppercase copy.

## Agreement with the serde codec

The serde codec in `fuzz/src/oracle` reads and writes the documents with `serde_json` 1.0.157 and the bodies with `base64` 0.23.1. This crate's codec writes the same bytes for every document and reads the same documents, with the same line and column in each refusal, except in three cases:

- A struct given as a JSON array is refused. `serde_json` reads an array's elements as the struct's fields in order.
- An object that repeats a key is refused, in a document and in any value inside one. `serde_json` keeps the last value of a repeated key in a value, and refuses a repeated field.
- In a document that isn't UTF-8, both refuse, but the line and column can differ. The codec reports the first byte that isn't UTF-8, where `serde_json` reports the first fault it reads up to.

## Checks

- `tests/conformance.rs` holds the types to the catalog's fields and variants, and runs the reference codec over the shared cases in `conformance/wire.json`.
- `tests/documents.rs` reads and renders the documents in `vectors/documents.json` and compares each answer with the one the serde codec gives: the rendered text, or the refusal's line and column. `fuzz/examples/vectors.rs` writes the file from the oracle.
- The workspace in `fuzz/` compares every document type, every tagged value inside one, and every body's Base64 with the serde codec in `fuzz/src/oracle`. It also sends raw and generated bodies, invalid UTF-8 among them, in both body forms. Each must come back as the same bytes, in a document that fits the room it was given. It generates documents of each type and damages some. The three cases under "Agreement with the serde codec" are counted, not compared. `cargo run --release --example replay -- random=<count> [seed=<n>]` in `fuzz/` replays the corpus and random inputs, and `cargo +nightly fuzz run wire` runs libFuzzer.
- `tests/conversions.rs` runs the vectors in `vectors/conversions.json`: malformed documents, request heads and methods, buffered requests and responses in both body forms, deadlines and counts, default directories, and nesting.
- `tests/host.rs` runs the vectors in `vectors/host.json`: the rules in the "Host operations" section.
- The workspace in `loom/` runs loom models of the request body over every interleaving of its writer, its reader and its fetch. A finished body delivers its last piece, with the writer kept or dropped. An abandoned body fails, and a refused write returns while its fetch goes on. `loom/tests/canaries.rs` runs each model again in a child process with one canary armed through `ANON_RPC_WIRE_LOOM_CANARY`, and checks that the child fails. A child, because loom aborts the process on a deadlock. Run them with `RUSTFLAGS="--cfg loom" cargo test --release` in `loom/`. The models build `host.rs`, `channel` and anon-rpc's body, error and value modules from their sources.
- `bench/` counts the codec's instructions, allocations and peak heap against the serde codec. The "Performance" section holds the method and the counts.

## Performance

`bench/` runs each workload through this codec and through the serde codec it replaced, kept in `fuzz/src/oracle`, and checks that both give the same answer. Given a workload, a side and a count, it runs only that, so `/usr/bin/time -l` can count retired instructions. With no arguments it prints allocations, peak heap and wall time. It builds with the repository's release profile, as the C ABI and Node libraries build this crate: opt-level `z` with LTO and one codegen unit, the root rows of 3 for the crates here, this crate among them, and the bench as the final crate at 3. The `o3` profile differs only in opt-level 3 throughout, so it also builds the serde codec at 3.

The workloads are the work the bindings do for one call:

- `head`: read a request head with four headers and build the request.
- `head-fields`: the same, with a `fields` map of three entries.
- `response`: write a response head with eight headers.
- `buffered-in`: read a buffered request with a body of 1,024 bytes and build the request.
- `buffered-out`: write a buffered response with a body of 4,096 bytes.
- `log`: write a log entry of four arguments.
- `value`: read a plain value, convert it, and write it back.

Instructions per call, Apple M5 Max, 2026-12-24, each the median of three counts over 20,000 calls, which agreed within 1.3%:

| Workload | This codec, release | serde, release | This codec, `o3` | serde, `o3` |
| --- | ---: | ---: | ---: | ---: |
| `head` | 12,523 | 14,470 | 12,631 | 13,933 |
| `head-fields` | 27,080 | 27,968 | 27,305 | 27,004 |
| `response` | 11,830 | 14,727 | 11,884 | 14,631 |
| `buffered-in` | 26,548 | 29,264 | 26,625 | 28,543 |
| `buffered-out` | 33,473 | 80,912 | 33,589 | 80,837 |
| `log` | 10,831 | 14,096 | 10,753 | 13,965 |
| `value` | 57,090 | 66,494 | 56,897 | 65,537 |

Allocations and peak heap bytes per call, the same at both profiles:

| Workload | This codec | serde |
| --- | ---: | ---: |
| `head` | 13 / 528 | 14 / 528 |
| `head-fields` | 32 / 1,465 | 32 / 2,673 |
| `response` | 19 / 1,093 | 21 / 1,439 |
| `buffered-in` | 14 / 1,896 | 16 / 2,746 |
| `buffered-out` | 20 / 11,999 | 24 / 23,709 |
| `log` | 15 / 867 | 19 / 2,169 |
| `value` | 85 / 3,857 | 107 / 8,893 |

The codec decodes bodies and tagged bytes with `vartime_decode_in_place`, so `buffered-in` takes 9% fewer instructions than the serde codec at the release profile and 7% fewer at `o3`. The body decodes in its own allocation, which saves one allocation and 850 bytes of peak heap.

A buffered response in the text form takes fewer instructions than in base64 at every size measured. For an eth_getLogs body of 1,049,019 bytes with this crate at opt-level `z`, the envelope takes 11,971,000 instructions as text. In base64 it takes 28,815,000, and the serde codec with `base64` 0.23 takes 23,752,000. Inside the React Native module, the same body read through `json()` takes 104,747,000 instructions in Hermes as text against 4,975,952,000 in base64.

The codec loses one workload at `o3`: `head-fields` takes 1% more instructions there, and 3% fewer at the release profile. `provisional-json` reads a small `Value` with more instructions than `serde_json` does.

`head` keeps the peak heap of the serde codec, which the strings that both keep set. Wall time at the release profile, with a load average near 15, has a wide spread. `head-fields` takes 952 to 974 ns against 999 to 1,046 and `buffered-in` 840 to 870 ns against 946 to 1,059, so each wins outside the serde codec's spread.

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
- A request head's `fields` must be a `map` plain value. The fields reach the worker as the request's `RequestFields`.
- A buffered request, as the React Native module hands it over, carries its head and its body in base64.
- Headers cross as `[name, value]` pairs, in order, with repeats kept apart.

## Deadlines and counts

The library checks deadlines and counts once, here, for every binding:

- A deadline in milliseconds is finite and not negative, and keeps its fraction.
- `max_workers` is a whole number from 1 to `u32::MAX`, and `spare` a whole number from 0 to `u32::MAX`.
- A group's `idle_close_ms` replaces the pool's.

## Directories

A Tor directory left out goes inside the `anon-rpc` directory under its root: the state directory under `data_root` and the cache directory under `cache_root`. Without a root, each goes under the platform's matching directory. The `storage_dir` and `data_root` fields of a specifier or bundle start parse, but nothing in the crate resolves them, because it refuses those starts with `NO_BUNDLE_HOST`.

## Starts

A worker start holds exactly one form: Tor, direct, specifier, or bundle. A direct start, `{"direct": true}`, starts `AnonRpcWorker::direct_for_tests` with or without the `tor` feature, and `{"direct": false}` names no form. `WorkerStart::start` checks the form once into a `Start`, which starts a worker on a loop of its own or, with `Start::worker_on`, on a loop that the host gives it, as a replacing worker does for the workers it starts. `WorkerStart::start` and `WorkerStart::starter` refuse a specifier or bundle start with `unsupported` and `NO_BUNDLE_HOST`, because worker bundles run only in the browser lanes.

## Host operations

The `host` module holds the operations both native bindings run for a host. Each binding brings its runtime. These types own none and never block.

- An operation is a call the host waits for or cancels. Cancelling wins over a result that arrives at the same time. The host gets the result once, the first time it asks. An operation whose task ends without a result, as when the task panics, finishes with `internal-error`. An operation whose loop refuses its task, as a full loop does, finishes at once with the loop's error, such as `queue-full`. At most `WAITERS_MAX` callers (64) wait on one operation at once; the next one gets `queue-full`.
- A request body writer feeds a streamed request body. A write waits until the request takes its data, and an empty write sends nothing. After the fetch fails, a write reports that failure. Dropping the writer before it finishes fails the body.
- The end of a request body, finished or abandoned, crosses on a queue of its own with one place. It always fits, so it always wakes a waiting reader, even when the writer still sees the body's queue as full. The reader takes the end before it looks for data, so it reads every piece written before the end.
- A write that the request stops reading fails at once. It reports the fetch's failure when the fetch has recorded it, and `cancelled` before that. It doesn't wait for the fetch to end: a 303 drops a streamed body while the fetch goes on to the next hop, and a server there can keep the fetch open, so the write could wait without a bound. The fetch's own result carries its error.
- A response body returns its next nonempty chunk, or the end. A failure repeats on every later read. Cancelling fails a blocked or later read with `cancelled`. Reads that overlap take turns, and at most `WAITERS_MAX` wait for a turn; the next one gets `queue-full`.
- The operations wait and wake through the bounded queue of `channel` and their own waiter lists, so they run on any executor.
