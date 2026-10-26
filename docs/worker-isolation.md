# Worker isolation outside the browser

The `anon-rpc` crate and `@0xbow/anon-rpc-rs-node` run the worker bundle in an embedded QuickJS interpreter whose only route out is the §7 capability API. SPEC §6 requires a harness to run untrusted worker code with no ambient access to the host. A browser gets that from a Web Worker in a null-origin iframe; a native host has to build it. This page gives the measurements from a Node prototype harness that led to QuickJS.

## Node's permission model is not a boundary

`node --permission` denies `fs`, `child_process`, `worker_threads`, add-ons, WASI, and FFI. Node's documentation says it does not protect against malicious code, and measurement agrees: a worker under `--permission --allow-fs-read=/` read `~/.ssh/id_ed25519`. With Landlock applied around the same process, the read failed with `EACCES`, although Node's permission checks allowed it. Node also cannot confine itself, because the Landlock system calls need FFI or an add-on, which `--permission` denies. The prototype used a small static Go launcher that applied the ruleset and then executed `node`.

`node:vm` is not a boundary either. A vm context receives host-realm functions, so `fetch.constructor` is the host's `Function`, and one call reaches the real `process`. Strict mode and pruning globals do not help: every function of the capability API leads to the host realm the same way.

## The limits of Landlock and seccomp

Confining Node with Landlock and seccomp worked, with structural costs:

- It runs only on Linux 5.13 or later, with a launcher binary per platform.
- The guest keeps an ambient platform that can be confined but not withheld. The minimal grant set still needed `/etc/ssl`, because OpenSSL opens its configuration in C code that Node's permission checks don't cover, and Node crashes without it. It also needed `/run/systemd/resolve`, because Landlock follows the `/etc/resolv.conf` symlink.
- Landlock's network rights cover TCP only from ABI 4 through 9; UDP arrives in ABI 10 (Linux 7.2). A seccomp filter closed UDP and abstract Unix sockets and denied 23 system calls, which matters only after a V8 or JIT bug, when every JavaScript-level check has already failed.
- Neither layer covers CPU time or memory, and neither covers `process.env`, so the child had to start with an empty environment.

## Why QuickJS

An interpreter makes the language runtime the boundary:

- A bare QuickJS context has the ECMAScript intrinsics and nothing else: no `console`, timers, `fetch`, streams, `WebAssembly`, `require`, or `process`. The guest prelude (`crates/anon-rpc/src/host/sandbox/prelude/`) defines the pure-computation platform (encoders, URL parsing, streams, `Headers`, `Response`) and then deletes the raw host bridge from the global object. Each global name the guest sees either carries no authority or is a capability the host chose to install.
- The structure closes the realm escape. A host function is a QuickJS function backed by a C callback, so `fn.constructor` is the guest realm's `Function`. Values cross the boundary only as copies (strings, numbers, byte buffers).
- `fetch` is a capability the host grants. The host performs every request, resolves the name, and applies its address policy to the address it resolved, so a worker cannot reach a refused address through a hostname.
- Runaway loops, recursion, and allocation fail the worker alone: an interrupt handler enforces a deadline, and the runtime caps the heap and the stack.
- It runs wherever the host runs. The cost is interpreter speed, roughly 50 times slower than V8 on compute, which matters little for RPC-shaped work.

## The Wasm isolate and the native one

The Node prototype ran QuickJS compiled to Wasm (quickjs-emscripten) on a `worker_thread`. Its memory boundary was the Wasm linear memory: guest code could address only that instance's memory. Because Wasm bounds-checks every access, the interpreter's C code couldn't read or write host memory. The stack was the weak point. Emscripten fixes the Wasm stack at 64 KiB, and QuickJS measures its stack budget against that stack, so QuickJS's 256 KiB default did not trigger. Deep recursion, or `JSON.stringify` of a deep object, exhausted the Wasm stack and raised a `RangeError` through the host. The prototype had to set a 48 KiB budget, which capped guest recursion near 276 frames.

`@0xbow/anon-rpc-rs-node` runs QuickJS compiled for the host through `rquickjs`, inside the `anon-rpc-node` add-on, which links the `anon-rpc` crate. Each worker gets a dedicated thread with an 8 MiB stack, a 64 MiB heap, a 1 MiB stack budget, and a 5-second deadline per guest entry. No linear memory surrounds the interpreter: the boundary is QuickJS's object model and the C bridge in `crates/anon-rpc/src/host/sandbox/bridge.rs`. A memory-safety bug in the interpreter therefore reaches the host process, where the Wasm build confined it to the instance. In exchange, the stack budget sits well inside a real thread stack, so guest recursion can go as deep as the 1 MiB budget allows. The same sandbox also serves every native platform the crate supports.
