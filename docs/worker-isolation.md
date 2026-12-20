# Worker isolation outside the browser

The native packages send every request over a Tor client that this repository writes in Rust and that runs in your process. The `anon-rpc` crate also has a direct path for tests, which skips Tor. Neither runs a worker bundle. SPEC §6 governs how a harness runs a worker's code, so in a native host it has nothing to confine, and the native packages don't claim §3.1 harness conformance.

The browser lanes are JavaScript harnesses and keep running bundles by address: the web harness, the browser extension harness, and React Native on the web. A browser gets §6 isolation from a Web Worker in a null-origin iframe.

Releases up to 0.4.0-beta.3 ran worker bundles natively, in an embedded QuickJS interpreter. That host is gone. It can return if a network ships a bundle that needs no WebAssembly, which QuickJS doesn't provide. The rest of this page records what the native host learned, for that case.

## Node's permission model is not a boundary

`node --permission` denies `fs`, `child_process`, `worker_threads`, add-ons, WASI, and FFI. Node's documentation says it does not protect against malicious code, and measurement agrees: a worker under `--permission --allow-fs-read=/` read `~/.ssh/id_ed25519`. With Landlock applied around the same process, the read failed with `EACCES`, although Node's permission checks allowed it. Node also cannot confine itself, because the Landlock system calls need FFI or an add-on, which `--permission` denies. The prototype used a small static Go launcher that applied the ruleset and then executed `node`.

`node:vm` is not a boundary either. A vm context receives host-realm functions, so `fetch.constructor` is the host's `Function`, and one call reaches the real `process`. Strict mode and pruning globals do not help: every function of the capability API leads to the host realm the same way.

## The limits of Landlock and seccomp

Confining Node with Landlock and seccomp worked, with structural costs:

- It runs only on Linux 5.13 or later, with a launcher binary per platform.
- The guest keeps an ambient platform that can be confined but not withheld. The minimal grant set still needed `/etc/ssl`, because OpenSSL opens its configuration in C code that Node's permission checks don't cover, and Node crashes without it. It also needed `/run/systemd/resolve`, because Landlock follows the `/etc/resolv.conf` symlink.
- Landlock's network rights cover TCP only from ABI 4 through 9; UDP arrives in ABI 10 (Linux 7.2). A seccomp filter closed UDP and abstract Unix sockets and denied 23 system calls, which matters only after a V8 or JIT bug, when every JavaScript-level check has already failed.
- Neither layer covers CPU time or memory, and neither covers `process.env`, so the child had to start with an empty environment.

## What an interpreter gave

The native host made the language runtime the boundary:

- A bare QuickJS context has the ECMAScript intrinsics and nothing else: no `console`, timers, `fetch`, streams, `WebAssembly`, `require`, or `process`. The host defined the pure-computation platform (encoders, URL parsing, streams, `Headers`, `Response`) in a prelude and then deleted the raw host bridge from the global object, so each global name the guest saw either carried no authority or was a capability the host chose to install.
- A host function was a QuickJS function backed by a C callback, so `fn.constructor` was the guest realm's `Function`. Values crossed the boundary only as copies (strings, numbers, byte buffers).
- The host performed every request, resolved the name, and applied its address policy to the address it resolved, so a worker could not reach a refused address through a hostname.
- An interrupt handler enforced a deadline per guest entry, and the runtime capped the heap and the stack, so runaway loops, recursion, and allocation failed the worker alone.

The cost was interpreter speed and the interpreter's C code in the host process. QuickJS compiled to Wasm (quickjs-emscripten) confined a memory-safety bug to the instance's linear memory, but Emscripten fixes the Wasm stack at 64 KiB, so the Node prototype had to set a 48 KiB stack budget, which capped guest recursion near 276 frames. The native host ran QuickJS compiled for the host on a dedicated thread per worker, with an 8 MiB stack, a 64 MiB heap, a 1 MiB stack budget, and a 5-second deadline per guest entry. There, the boundary was QuickJS's object model and the C bridge, and an interpreter bug reached the host process.
