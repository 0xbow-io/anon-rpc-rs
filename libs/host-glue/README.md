# host-glue

host-glue holds the crossings between Rust and the hosts that load it, with no third-party dependencies. Each crate declares its host's interface as the host's headers declare it, and keeps every `unsafe` crossing in one place.

| Crate | Library | Host |
| --- | --- | --- |
| `provisional-node-api` | `node_api` | Node.js, through Node-API 8 |
| `provisional-wasm-abi` | `wasm_abi` | A JavaScript engine that loads a `wasm32-unknown-unknown` module |

The package names are provisional. Dependents name each crate by its library name through `package =`, so the final names change only manifests.

## node-api

node-api is the crossing an addon makes into Node-API. A method is a plain Rust function, and `method!` reads its arguments and converts its answer. `js_object!` gives a struct its JavaScript object form, and `module!` defines the entry point Node calls to register the addon's methods.

```rust
use node_api::{Env, JsResult, Method, Promise, method};

fn fits(left: u32, right: u32) -> bool {
    left.checked_add(right).is_some()
}

fn later(env: Env, value: String) -> JsResult<Promise> {
    let (deferred, promise) = node_api::deferred(env)?;
    std::thread::spawn(move || deferred.resolve(value));
    Ok(promise)
}

const METHODS: &[Method] = &[
    method!("fits" => fits(u32, u32)),
    method!("later" => env later(String)),
];

fn exports() -> [&'static [Method]; 1] {
    [METHODS]
}

node_api::module!(exports);
```

It converts strings, booleans, `u32`, `i64`, `Uint8Array` bytes, `Buffer` values, optional values and objects. `Uint8Array` bytes are copied before the call returns. A `Buffer` answer hands Node the vector's memory, or a copy where the runtime refuses external buffers. A string argument longer than `MAX_STRING_BYTES` is refused before any allocation: the bound allows three UTF-8 bytes for each unit of V8's longest string, which is shorter than 2^29 units. `js_object!` defines all of an object's properties in one Node-API call, writable, enumerable and configurable, so the object reads in JavaScript as one built by assignment.

A `Deferred` settles its promise from any thread through a threadsafe function, converts the value on the JavaScript thread, and rejects the promise when dropped unsettled; the environment's teardown cancels a settlement still pending. Until it settles, its threadsafe function keeps Node's event loop alive. `deferred_named` sets the async resource name that `async_hooks` reports for that function, and `deferred` uses `node_api_settle`. An `External` hands JavaScript a Rust value as an opaque external and frees it when JavaScript collects it or the environment tears down. Its type's 128-bit tag marks it, so a value of another type or of another addon is refused. Pick each type's tag at random, once.

When a Node-API call fails, the method throws the exception already pending, or else an `Error` whose `code` is napi-rs's name for the status, which the addons' TypeScript layers and their callers match on. A method that panics throws a `GenericFailure` error, because a panic must not unwind into Node. Invoke `module!` once in the addon's crate.

On Unix the dynamic loader resolves the declarations from the Node process that loads the addon, so a macOS addon links with `-undefined dynamic_lookup`. On Windows, node-api looks each declaration up in the host executable when Node registers the addon, so a renamed or embedding host still works.

## wasm-abi

wasm-abi is the crossing between a WebAssembly module and glue written by hand, with no code generator. An export takes and returns plain words: the glue copies each byte or string argument into a buffer the module allocates, and the export takes it with `take_bytes` or `take_string` and ends with `finish`, which leaves the answer or the thrown error for the glue to copy out.

```rust
#[unsafe(no_mangle)]
pub extern "C" fn demo_upper(ptr: usize, len: usize) -> u32 {
    wasm_abi::finish(|| Ok(wasm_abi::take_string(ptr, len)?.to_uppercase()))
}
```

The glue can hold at most `MAX_OUTSTANDING` (64) buffers on a thread before exports take them. An export takes a handful at most, so more means the glue lost track of some, and `wasm_abi_alloc` returns null. `take_string` wipes the bytes of an argument that isn't UTF-8. A `Thrown::plain` error has no `code`, for a call that the glue's own state refuses, such as one on a freed object, and `Thrown::numbered` serves a module whose glue sets `numericCodes`.

`Handles` gives each Rust value a class holds a numbered handle, which a freed or stale handle can't reach. A handle is a nonzero `u32` that packs the slot's index plus one in its low 20 bits and the slot's generation in its high 12 bits, so a stale handle finds nothing until its slot has been reused 4,096 times. Each table belongs to one thread and has no lock, so the body that `Table::using` runs must not use the same table, which panics. `HostBytes` reads and writes an array the glue keeps on its side, such as a zkey, in windows. The glue holds an array only for the call it was passed to or made in, and only on its own thread. So `HostBytes` isn't `Send`, and an export keeps it only to answer with it; its `len` is 0 once the glue no longer holds the array. `fill_random` draws from the host's `crypto.getRandomValues`. With the `threads` feature, on a build with shared memory, the module makes its thread pool on Web Workers through the parallelize library's handshake. Each worker runs its own instance on the one shared memory, with a stack and TLS block that the calling thread allocates with `wasm_abi_thread_alloc` before the worker runs any Rust. Those blocks are never freed.

The glue's side is `js/wasm_abi.js`, an ES module with the `WasmAbi` class, which a package ships beside its own glue. It loads the module, passes arguments, throws a module's error as an `Error` with its `code`, frees handles that JavaScript collects, and starts the workers' threads. The module wipes each buffer it frees and the result once the glue has copied it, and the glue zeroes its UTF-8 copy of each string argument.

## Assurance

- **Kani proofs.** `src/proofs.rs` in each crate runs its `unsafe` blocks against a model of the host. In node-api, each `unsafe` block of `src/lib.rs` runs in a harness, among them the entry point `module!` defines, which hands its lists to `register_module`. The Windows lookups in `src/sys.rs` are compiled out under Kani, which runs the model in their place. The model can refuse any call and answer anything the host's contract allows, for strings and arrays of up to three bytes. Each model function reads what it is told it can read and writes what it is told it can write, so a wrong pointer, length or lifetime fails the proof, and so does a box freed twice. The node-api harnesses also settle one promise under each order of the worker's end, the event loop's turn and the environment's teardown: the promise settles at most once, and nothing is left registered. The wasm-abi harnesses show that only the exact address and length of a buffer takes it, once, and that a handle gives back its slot and generation. `cargo kani -p provisional-node-api` and `cargo kani -p provisional-wasm-abi` run them. Kani runs one thread and has no unwinding, so the proofs leave out a panic that crosses a method, and they assume that each declaration matches the host's function.
- **Replay against hosts that fail and lie.** The workspace in `fuzz/` defines the Node-API functions and the glue's imports. It runs generated programs of calls, worker ends, event-loop turns, collections and teardowns. The host fails any one call with any status, throws, or lies: a string longer than V8 makes, a typed array longer than memory, an external that holds null. The host follows Node's documentation and `js_native_api_v8.cc` and `node_api.cc` for statuses, the order of cleanup hooks and the life of a threadsafe function. Node finalizes a function when its last thread releases it or one aborts it, and finalizing drains its queue with a null environment. A call that fails with `napi_generic_failure` and leaves an exception pending reproduces what `CHECK_MAYBE_EMPTY` in `js_native_api_v8.cc` does when V8 threw. A model works out each call's answer or exception and how often each promise settles. The harness also counts every finalizer, cleanup hook and allocation, and checks that wasm-abi zeroes each buffer it frees. Twelve planted bugs, among them a promise settled twice and a stale handle that finds a value, must each be caught. The replay requires every class to be reached, and every canary armed, on at least 0.05% of the programs, and takes at most 10,000,000 programs. Its digest is 64-bit FNV-1a, which compares two runs of one seed and isn't a cryptographic hash. To replay 20,000 programs from each of two seeds against the committed digests, run:

  ```sh
  cargo run --release --locked --manifest-path libs/host-glue/fuzz/Cargo.toml --example replay -- --seed 1 --digest 3f1fa02c1cce5b3e
  cargo run --release --locked --manifest-path libs/host-glue/fuzz/Cargo.toml --example replay -- --seed 2 --digest 0ce0a296d46ce0ad
  ```

- **Known-answer vectors.** `src/vectors.rs` in each crate holds the names of Node-API's statuses, and the bytes that `js/wasm_abi.js` decodes. `cargo test --locked -p provisional-node-api -p provisional-wasm-abi` runs them.

The replay runs each program on one thread. The worker that settles a promise and the teardown of its environment each hold the promise's lock for their whole step. One runs after the other, and the replay and the proofs run both orders.

## Performance

`bench/` counts the instructions of one crossing on an Apple M5 Max, over a host whose functions return at once. Each case runs the bench again under `/usr/bin/time -l` with zero crossings and with many, so setup and process start cancel. It keeps the smallest of the repetitions, because other load on the machine only adds. The bench runs only on macOS, where `/usr/bin/time -l` reports the hardware counters:

| Crossing | Instructions |
| --- | ---: |
| node-api: read a 64-byte string | 655 |
| node-api: copy a 64-byte `Uint8Array` | 450 |
| node-api: answer a 4 KiB `Buffer` | 1,293 |
| node-api: read and answer an object | 1,069 |
| node-api: make and settle a promise | 2,420 |
| wasm-abi: take a 4 KiB string and end the call | 3,424 |
| wasm-abi: add, read and remove a handle | 146 |

This implementation is unaudited. Get an external audit before you use it in production.

## License

MIT OR Apache-2.0.
