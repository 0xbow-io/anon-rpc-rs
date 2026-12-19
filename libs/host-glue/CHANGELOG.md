# Changelog

## [Unreleased]

The host-glue library has no release, and its API might change before 0.1.0.

### Added

- node-api, moved from this repository's Node.js addon: Node-API 8 declarations, the `method!`, `js_object!` and `module!` macros, value conversions, `Buffer`, `Object`, and promises that any thread settles.
- `External`, which hands JavaScript a tagged Rust value, `deferred_named`, and the `u32` and `()` answers.
- wasm-abi, the crossing between a WebAssembly module and hand-written glue: argument buffers, the result and thrown errors, handle tables, arrays the glue holds, the host's entropy, a thread pool on Web Workers, and the glue's runtime `js/wasm_abi.js`.
- `MAX_STRING_BYTES`, the most bytes of UTF-8 that node-api reads from one JavaScript string.

### Changed

- `js/wasm_abi.js` writes a string argument with one `TextEncoder.encodeInto` into a buffer of the string's length. It used to count the UTF-8 bytes in a JavaScript loop and copy an ASCII string one character at a time. A string that isn't ASCII moves into a buffer of its exact length, so the module still takes each buffer at its exact address and length. In Node 24, passing a 4 KiB ASCII string takes 21,624 instructions where it took 316,689, and a 4 KiB string of 2-byte characters takes 152,677 where it took 189,370.

### Fixed

- node-api throws when a host reports a string longer than V8 makes, or more bytes than the string's length. It used to allocate for the first and to return extra NUL characters for the second.
- node-api throws when a host reports a `Uint8Array` longer than memory, or an external that holds null. It used to read through them.
- `wasm_abi_alloc` returns null for a length that no buffer can have. It used to abort the module.
