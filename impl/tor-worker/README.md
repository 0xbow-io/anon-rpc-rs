# anon-rpc Tor worker

The [anon-rpc](../../SPEC.md) worker that routes calls over Tor. The Tor
client is first-party Rust compiled to WebAssembly
([`anon-rpc-tor-wasm`](../../crates/anon-rpc-tor-wasm)). This directory
holds the glue that runs it under `anonRpcWorker` (§7), and the build.

The worker takes one setting, `config.gateways`: a list of KPS addresses of
gateways that speak tor-js-gateway's `PROTOCOL.md`. It bootstraps from the
directory a gateway serves, has the Tor client check it, and stores it in
worker storage for the next start. The Tor client then builds circuits
through `CONNECT` tunnels on the same gateway.

Each `fetch` call runs as HTTP/1.1 on a Tor stream, over TLS for `https`.
The response body streams. The worker follows no redirects. Calls under
different `anonOptions.isolationKey` values never share a circuit. A
failed call's error carries `code` and, for a failure inside Tor,
`torKind`.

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
directory in `crates/anon-rpc-tor/fixtures` and refuses every tunnel, so
a call fails with `network-error` and a `torKind`. Set `CHROMIUM_PATH` to
use a Chromium other than the one Playwright installs. `measure` times the
client's directory load in Node. `test:live` boots against the
demonstration gateway in `adopters.json5`, or the one `GATEWAY` names, and
asks a public Ethereum RPC, or the one `RPC` names, for `eth_chainId` over
Tor.
