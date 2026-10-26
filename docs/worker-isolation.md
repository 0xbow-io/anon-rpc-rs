# Worker isolation outside the browser

SPEC §6 requires a harness to run untrusted worker code with no ambient access to the host. A browser gets that from a Web Worker in a null-origin iframe. A native host has to build it. This note records what a Node prototype harness measured on the way to the design that `crates/anon-rpc` and `@0xbow/anon-rpc-rs-node` use today: the worker bundle runs in an embedded QuickJS interpreter whose only route out is the §7 capability API.

## Node's permission model is not a boundary

`node --permission` denies `fs`, `child_process`, `worker_threads`, add-ons, WASI, and FFI. Node's documentation says it does not protect against malicious code, and measurement agrees: a worker under `--permission --allow-fs-read=/` read `~/.ssh/id_ed25519`. With Landlock applied around the same process, the read failed with `EACCES` even though Node's own checks were wide open. Node also cannot confine itself, because the Landlock system calls need FFI or an add-on, which `--permission` denies. The prototype used a small static Go launcher that applied the ruleset and then executed `node`.

`node:vm` is not a boundary either. A vm context receives host-realm functions, so `fetch.constructor` is the host's `Function`, and one call reaches the real `process`. Strict mode and pruning globals do not help: every function of the capability API is the same door.

## The limits of Landlock and seccomp

The kernel strategy worked, with costs that turned out to be structural:

- It runs only on Linux 5.13 or later, with a launcher binary per platform.
- The guest keeps an ambient platform that can be confined but never withheld. The minimal grant set still needed `/etc/ssl` (OpenSSL opens its configuration below Node's permission checks and aborts without it) and `/run/systemd/resolve` (Landlock follows the `/etc/resolv.conf` symlink).
- Landlock's network rights cover TCP only from ABI 4 through 9; UDP arrives in ABI 10 (Linux 7.2). A seccomp filter closed UDP and abstract Unix sockets and denied 23 system calls, which matters only after a V8 or JIT bug, when every JavaScript-level check has already failed.
- Neither layer covers CPU time or memory, and neither covers `process.env`, so the child had to start with an empty environment.

## Why QuickJS

An interpreter makes the boundary the language runtime instead of the operating system:

- A bare QuickJS context has the ECMAScript intrinsics and nothing else: no `console`, timers, `fetch`, streams, `WebAssembly`, `require`, or `process`. The guest prelude (`crates/anon-rpc/src/host/sandbox/prelude/`) defines the pure-computation platform (encoders, URL parsing, streams, `Headers`, `Response`) and then deletes the raw host bridge from the global object, so the guest's global names are either authority-free or a capability the host chose to install.
- The realm escape is closed structurally. A host function is a QuickJS function backed by a C callback, so `fn.constructor` is the guest's own `Function`. Values cross as copies (strings, numbers, byte buffers), never as shared objects.
- `fetch` is a grant, not a platform fact. The host performs every request, resolves the name, and applies its address policy to the resolved address, so the policy is a boundary rather than a filter.
- Runaway loops, recursion, and allocation fail the worker alone: an interrupt handler enforces a deadline, and the runtime caps the heap and the stack.
- It runs wherever the host runs. The cost is interpreter speed, roughly 50 times slower than V8 on compute, which matters little for RPC-shaped work.

## The WASM isolate and the native one

The Node prototype ran QuickJS compiled to WASM (quickjs-emscripten) on a `worker_thread`. Its memory boundary was the WASM linear memory: guest code could only address that instance's memory, and the interpreter's own C code was memory-safe with respect to the host because WASM bounds-checks every access. The stack was the sharp edge. Emscripten fixes the WASM stack at 64 KiB, and QuickJS measures its stack budget against that stack, so QuickJS's 256 KiB default never fired: deep recursion, or `JSON.stringify` of a deep object, exhausted the WASM stack and raised a `RangeError` through the host. The prototype had to set a 48 KiB budget, which capped guest recursion near 276 frames.

`packages/node` runs native QuickJS through `rquickjs`, inside the `anon-rpc-node` add-on, which links the `anon-rpc` crate, on a dedicated 8 MiB thread per worker, with a 64 MiB heap, a 1 MiB stack budget, and a 5-second deadline per guest entry. There is no linear memory around the interpreter: the boundary is QuickJS's own object model and the C bridge in `crates/anon-rpc/src/host/sandbox/bridge.rs`. A memory-safety bug in the interpreter would therefore reach the host process, where in the WASM build it would have stayed inside the instance. In exchange, the stack budget sits well inside a real thread stack, guest recursion is not artificially shallow, and the same sandbox serves every native platform the crate supports.
