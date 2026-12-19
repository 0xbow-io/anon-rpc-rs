# anon-rpc Tor worker

The [anon-rpc](../../SPEC.md) worker that routes calls over Tor. The Tor
client is first-party Rust compiled to WebAssembly
([`anon-rpc-tor-wasm`](../../crates/anon-rpc-tor-wasm)). This directory
holds the glue that runs it under `anonRpcWorker` (§7), and the build.

The worker takes one setting, `config.gateways`: a list of KPS addresses of
gateways that speak tor-js-gateway's `PROTOCOL.md`. It bootstraps from the
directory a gateway serves, checks it, and stores it in worker storage for
the next start. The Tor client then builds circuits through `CONNECT`
tunnels on the same gateway. Calls fail with `unsupported` until the HTTP
client over Tor lands.

## Build

[`build.sh`](build.sh) builds the bundle reproducibly and prints its
`keccak256` hash, which a specifier's `workerHash()` pins:

```sh
./build.sh
```

The Rust toolchain is the one `rust-toolchain.toml` pins, and esbuild is
the one `impl/bun.lock` pins. The script remaps every build path, so two
checkouts at different paths give the same bytes. It writes the module to
`build/` and the bundle to `dist/anon-rpc-tor-worker.js`.

## Test

```sh
npm run typecheck
npm run test:browser
npm run measure
npm run test:live
```

`test:browser` boots the bundle in headless Chromium through the browser
harness against a fake gateway on a real KPS peer. The gateway serves the
directory in `crates/anon-rpc-tor/fixtures`. Set `CHROMIUM_PATH` to use a
Chromium other than the one Playwright installs. `measure` times the
directory check in Node. `test:live` boots against the demonstration
gateway in `adopters.json5`, or the one `GATEWAY` names, and waits for the
client to build a circuit through the real Tor network.
