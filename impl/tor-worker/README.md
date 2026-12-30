# anon-rpc Tor worker

The [anon-rpc](../../SPEC.md) worker that routes calls over Tor. The Tor
client is first-party Rust compiled to WebAssembly
([`anon-rpc-tor-wasm`](../../crates/anon-rpc-tor-wasm)). This directory
holds the glue that runs it under `anonRpcWorker` (§7), and the build.

The worker takes one setting, `config.gateways`: a list of KPS addresses of
gateways that speak tor-js-gateway's `PROTOCOL.md`. It bootstraps from the
directory a gateway serves, has the Tor client check it, and stores its
documents in worker storage for the next start, with what the client
fetches later over Tor. The Tor client then builds circuits
through `CONNECT` tunnels on the same gateway. The worker signals ready,
and takes calls, after a channel to one of its guards opens. tor-js also
waits for a channel, to any relay.

Each `fetch` call runs on a Tor stream, over TLS 1.3 or TLS 1.2 for
`https`. A call alone at its origin uses HTTP/1.1, and calls to the same isolation key and
origin can share an HTTP/2 connection. A call that sets neither
`Accept-Encoding` nor `Range` asks for gzip, and the worker hands the host
the decoded body, as SPEC §9.2 states. The response body streams. The
worker follows no redirects, and a call with `redirect: "error"` fails
with `network-error` when a redirect answers it. Calls under different
`anonOptions.isolationKey` values never share a circuit, and a key that
isn't a string of 1 to 256 bytes fails the call with `unsupported`. A
failed call's error carries `code` and, for a failure inside Tor,
`torKind`. The [`anon-rpc-tor-wasm` README](../../crates/anon-rpc-tor-wasm/README.md)
has the rules, the bounds and where the worker differs from Arti and
tor-js.

Every gateway exchange and `CONNECT` tunnel is a stream on one KPS
connection per gateway, as in tor-js, so the page holds one WebRTC
connection rather than one per stream. A connection that closes resets
its streams, and the next stream dials again.

A path that dies without notice, such as a move from Wi-Fi to cellular,
closes the connection only when WebRTC's consent checks fail, about 15
seconds later. Chromium opens a stream on such a connection at once,
without the peer's acknowledgement. A tunnel opened in that window
waits for the close, or for the 10 seconds that Arti gives a channel
through a transport, whichever comes first. The native driver applies
Arti's 5 seconds for a direct channel as `CONNECT_MS_MAX`.

## Build

[`build.sh`](build.sh) builds the bundle reproducibly and prints its
`keccak256` hash, which a specifier's `workerHash()` pins:

```sh
./build.sh
```

The Rust toolchain is the one `rust-toolchain.toml` pins, and esbuild and
zopfli are the ones `impl/bun.lock` pins. The script remaps every build
path, so two checkouts at different paths give the same bytes. It writes
the module and its deflated copy to `build/` and the bundle to
`dist/anon-rpc-tor-worker.js`. The bundle carries the module deflated and
inflates it with `DecompressionStream("deflate-raw")` as it compiles, so
it needs Chrome 103, Firefox 113 or Safari 16.4.

## Specifier

The worker's specifier is
[`0x46c385EC40C59E97F52F9D9DC192A4d7fb392c7d`](https://etherscan.io/address/0x46c385EC40C59E97F52F9D9DC192A4d7fb392c7d#readContract)
on mainnet, and `AnonRpcWorker.tor()` starts the bundle it pins. A single
key held by 0xbow owns the contract and can change that bundle. To run only a
bundle you have reviewed, build it, then pass its hash as
`expectedWorkerHash`. To read the contract, run:

```sh
anon-rpc-specifier read 0x46c385EC40C59E97F52F9D9DC192A4d7fb392c7d \
  --rpc-url https://ethereum-rpc.publicnode.com
```

## Test

```sh
npm run typecheck
npm test
npm run test:browser
npm run measure
npm run test:live
npm run test:live:remote
```

`npm test` checks what the glue does without the module: its clock, the
isolation keys it refuses, and how it reads and encodes a call.

`test:browser` first drives the built module in Node and checks that every
event gives back the buffers it took, with and without an isolation key.
Then it boots the bundle in headless Chromium through the browser
harness against a fake gateway on a real KPS peer. The gateway serves the
directory in `crates/anon-rpc-tor/fixtures` and refuses every tunnel, so
the client bootstraps but no guard channel opens, and the worker stays
not ready. Each boot must make one KPS connection to the gateway. A
second boot must use the stored directory, and a third, with the
worker's clock past the consensus's tolerance, must fetch the directory
again. Playwright's clock doesn't reach a Web Worker, so the test pins
the worker's clock in the bundle bytes it serves and hashes. Set
`CHROMIUM_PATH` to use a Chromium other than the one Playwright installs. `measure` times the
client's directory load in Node. `test:live` boots against the
demonstration gateway in `adopters.json5`, or the one `GATEWAY` names, and
asks a public Ethereum RPC, or the one `RPC` names, for `eth_chainId` over
Tor.
`test:live:remote` runs the same gate in a browser that Playwright doesn't
drive, such as Safari on the iOS Simulator or Chrome on an Android emulator.
It serves the page and waits for a browser to open the URL it prints.
`GATEWAY` names the gateway as that browser reaches it, and `ORIGIN` the
origin it loads the page from. The iOS Simulator reaches this machine at
`127.0.0.1`. An Android emulator reaches it at `10.0.2.2`, and loads the page
from `http://localhost:8790` after `adb reverse tcp:8790 tcp:8790`, so the page
is a secure context.

### Directory load against tor-js

```sh
npm run measure:tor-js -- <anon-rpc-worker.js> [bootstrap.zip.zst] [runs]
```

`measure:tor-js` times the directory load against tor-js on one
bootstrap archive, in Node and in headless Chromium. Its arguments are
the tor-js anon-rpc worker bundle, a `/bootstrap.zip.zst` saved from a
gateway, and the run count, which defaults to 7. With the archive
argument empty or left out, it uses the fixture archive.

Ours is `tor_directory_load` up to a usable directory. tor-js runs under a
stub `anonRpcWorker` whose gateway never connects, timed from taking the
archive until its directory manager reports the directory complete. Both
read a clock pinned ten minutes after the consensus's valid-after, so an
old archive loads too. Each tor-js run starts cold in a new Node process
or browser context. The first run of ours is the cold one.

For each place the script prints one JSON line: the median, minimum and
maximum time of each client, and the linear memory of each. Set `WASM`
to time a module other than the one in `build/`, and `CHROMIUM_PATH` as
for `test:browser`.
