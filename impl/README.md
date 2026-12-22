# anon-rpc reference implementation

A working [anon-rpc](../SPEC.md) harness for browsers and conforming workers,
in seven npm workspaces, with the documentation site and a patched KPS server
beside them:

- [harness-core/](harness-core/): the harness code that does not depend on
  where a harness runs (spec types, §4 verification, the call and log
  queues, §9.4 plain values). It's released as
  `@0xbow/anon-rpc-rs-harness-core`, and both harnesses pin its exact version.
- [browser-harness/](browser-harness/): the wallet-side runtime (the §3.1
  conformance target), released as
  `@0xbow/anon-rpc-rs-browser-harness`.
- [passthrough-worker/](passthrough-worker/): the minimal template worker
  (the §3.2 conformance target), a pure fetch passthrough. To write an
  anon-client, copy that directory. It carries a copy of the worker-facing
  spec types, so it stands alone. It isn't published to npm: workers are
  distributed by content hash through specifier resolvers (§4).
- [test-worker/](test-worker/): the worker the end-to-end test drives. It
  adds the wider capability surface (KPS routing, persistent storage) to the
  passthrough behavior.
- [browser-extension-harness/](browser-extension-harness/): the browser
  harness packaged for Manifest V3 (MV3) browser extensions, released as
  `@0xbow/anon-rpc-rs-browser-extension-harness`.
- [demo-extension/](demo-extension/): the balance-watcher demo built as an
  MV3 extension on that package.
- [tor-worker/](tor-worker/): the Tor worker, the first-party Tor client in
  WebAssembly behind the §3.2 worker interface. `build.sh` builds it
  reproducibly.
- [site/](site/): the Vocs documentation site, with a live
  balance-watcher demo of the browser harness. It isn't a workspace: it
  installs from its own `bun.lock`, and resolves the browser harness from
  the workspaces' install.
- [third_party/kpstreams-server/](third_party/kpstreams-server/): the patched
  copy of `@kpstreams/server` that the tests' KPS peers run on. It isn't a
  workspace or published: it installs from its own `bun.lock`, and the tests
  import it by path.

The release installs only the workspaces, so it installs neither the site's
packages nor the KPS server's. It installs them with `--production`, which
takes the `dependencies` of `impl/package.json` (esbuild, TypeScript and the
Node types that the harness builds use) and leaves out every
`devDependencies` entry, the test engines and oracles among them.

[crates/anon-rpc-specifier](../crates/anon-rpc-specifier/) holds the onchain
half of §4: the `WorkerSpecifier` reference contract and the
`anon-rpc-specifier` tool that publishes a worker with it.

The harness runs hash-pinned worker code inside a Web Worker in a null-origin
sandboxed iframe (§6), and exposes the `AnonRpcWorkerApi` capability surface
(§7 to §13) across the `postMessage` boundary. That surface includes a real
KPS transport, which the host bridges to the worker. The host runs
[`@kpstreams/webrtc-client`](https://www.npmjs.com/package/@kpstreams/webrtc-client)
from [KPS](https://ethereum.github.io/kps/), in a patched copy that
[`third_party/PATCHES.md`](../third_party/PATCHES.md) describes.

## Architecture

The following diagram shows the host page, the sandboxed iframe, the Web
Worker, and the port that connects them:

```text
 host page ───────────────────────────────┐
  AnonRpcWorker (§5)                      │  null-origin iframe (allow-scripts)
   • reads specifier, verifies keccak     │   iframe-boot: blob-spawns the Worker,
     hash of bundle bytes (§4)            │   relays the entangled port
   • runs real KPS client (WebRTC)        │        │
   • bridges kps / storage / log / calls  │        ▼
   • exposes worker.fetch                 │   Web Worker
                                          │    worker-runtime (harness): builds
        MessageChannel port ──────────────┼──▶  anonRpcWorker, importScripts the
        (relayed once through the iframe, │     verified bundle
         then host↔worker direct)         │    worker bundle (hash-pinned):
                                          │     acceptCall loop, fetch passthrough
                                          │     (+ kps/storage in the test worker)
```

The capability port carries a small RPC of requests, responses, and events
([browser-harness/src/protocol.ts](browser-harness/src/protocol.ts)). Stream
bytes, for KPS streams and streamed call bodies, cross through the stream relay
([browser-harness/src/stream-relay.ts](browser-harness/src/stream-relay.ts)),
because Safari before 27 cannot transfer a stream over the `MessagePort`. The
side holding a stream answers the other side's reads and writes, one chunk per
call. A relayed readable keeps up to about 1 MiB of reads in flight, so
backpressure reaches the real stream. Lifecycle calls such as `closeWrite` and
`cancelRead` round-trip as RPC. The harness holds the WebRTC transport, and
the worker reaches KPS through the port.

### Source map

The following table lists each source file and its role:

| File | Role |
| --- | --- |
| [`harness-core/src/spec-types.ts`](harness-core/src/spec-types.ts) | Spec type surface (§5, §7 to §13), shared by every harness: re-exports [`host-types.ts`](harness-core/src/host-types.ts) and [`worker-types.ts`](harness-core/src/worker-types.ts); `cargo xtask generate` copies `worker-types.ts` into the workers |
| [`harness-core/src/specifier.ts`](harness-core/src/specifier.ts) | §4: specifier read (`eth_call` and ABI decoding) and keccak256 check; a harness that has KPS adds the `kps:` resolver entries |
| [`harness-core/src/call-queue.ts`](harness-core/src/call-queue.ts), [`log-queue.ts`](harness-core/src/log-queue.ts) | §8 inbound-call queue, §13.1 log retention |
| [`harness-core/src/plain-values.ts`](harness-core/src/plain-values.ts), [`plain-value.ts`](harness-core/src/plain-value.ts) | §9.4 plain values and §9.1 forwarded init entries, copied from the Node package; a JSON encoding of plain values for JSON-only hops |
| [`harness-core/src/errors.ts`](harness-core/src/errors.ts) | §12 error marshalling across every harness boundary |
| [`browser-harness/src/protocol.ts`](browser-harness/src/protocol.ts) | `PortRpc`: requests, responses, events, transfers, and `AbortSignal` propagation across the port |
| [`browser-harness/src/stream-relay.ts`](browser-harness/src/stream-relay.ts) | Stream relay: byte streams across the port, a chunk per call, read ahead within a bounded window, with backpressure |
| [`browser-harness/src/host/AnonRpcWorker.ts`](browser-harness/src/host/AnonRpcWorker.ts) | Host class (§5): boot, iframe, the `fetch` and `acceptCall` queue, storage, and logs |
| [`browser-harness/src/host/kps-bridge-host.ts`](browser-harness/src/host/kps-bridge-host.ts) | Host side of KPS, using the real `@kpstreams/webrtc-client` (patched copy in `kps-client/`) |
| [`browser-harness/src/host/idb-storage.ts`](browser-harness/src/host/idb-storage.ts) | §11 storage backend: IndexedDB, namespaced per specifier address, with an in-memory fallback |
| [`browser-harness/src/iframe/iframe-boot.ts`](browser-harness/src/iframe/iframe-boot.ts) | Null-origin iframe: spawns the worker and relays the port |
| [`browser-harness/src/worker/worker-runtime.ts`](browser-harness/src/worker/worker-runtime.ts) | Harness code in the Worker: builds `anonRpcWorker` and loads the bundle |
| [`browser-harness/src/worker/anon-rpc-worker-api.ts`](browser-harness/src/worker/anon-rpc-worker-api.ts) | Worker-side capability proxies |
| [`passthrough-worker/src/passthrough-worker.ts`](passthrough-worker/src/passthrough-worker.ts) | The minimal §3.2 worker template: pure fetch passthrough, with a copy of the worker-facing types |
| [`test-worker/src/test-worker.ts`](test-worker/src/test-worker.ts) | End-to-end test worker: passthrough, routing over KPS by `x-kps-addr`, and a persisted call counter |
| [`crates/anon-rpc-specifier/contract/src/WorkerSpecifier.sol`](../crates/anon-rpc-specifier/contract/src/WorkerSpecifier.sol) | §4 reference specifier contract (owner-updatable, renounceable) |
| [`crates/anon-rpc-specifier`](../crates/anon-rpc-specifier/) | The `anon-rpc-specifier` command, which publishes a worker onchain: hash, verify resolvers, deploy, and read back |

## Prerequisites

The workspaces need the following:

- Node 22.15 or a later 22.x release, Node 24, or Node 26. Waku, which builds
  the site, supports only these release lines; CI uses Node 24. Every KPS
  component comes from npm or this repository. The harness carries
  `@kpstreams/webrtc-client`, and the end-to-end test runs its peers
  in-process on `@kpstreams/server`, so you don't need a Go toolchain or a
  [KPS](https://github.com/ethereum/kps) checkout.
- For the site smoke test only, `anvil` from [Foundry](https://getfoundry.sh)
  and the Rust toolchain. The test deploys a specifier on a local chain with
  `anon-rpc-specifier`, and skips when `anvil` is absent.
- For the browser tests, the Playwright builds of Chromium and Firefox. To
  install them, run `npx playwright install --with-deps chromium firefox`
  once.

## Build and test

Run the commands in this section from the `impl/` directory unless a step
gives another directory. To install, build, type-check, and test every
workspace, the site and the KPS server, run the following:

```sh
bun install
bun install --cwd site
bun install --cwd third_party/kpstreams-server
npm run build
npm run typecheck
npm --prefix site run typecheck
npm --prefix site run build
npm test
npm --prefix third_party/kpstreams-server test
npm --prefix site test
npm run test:e2e
```

The commands do the following:

- `bun install` installs every workspace from `bun.lock`. The site and the
  KPS server install from their own `bun.lock` files.
- `npm run build` builds every workspace: the harnesses, the passthrough and
  test workers, and the demo extension. The site's build comes after it,
  because the site carries the browser harness and the demo extension.
- `npm run typecheck` builds every workspace, then runs `tsc --noEmit` in each
  TypeScript workspace. The site's `typecheck` checks it against the browser
  harness's source.
- `npm test` runs each workspace's tests. They are the unit tests of the
  harness core and the browser harness (`node --test`), the unit and browser
  tests of the browser extension harness, and the demo extension's Chromium
  test. The KPS server's `test` runs its unit tests (`node --test`), and the
  site's runs the site smoke test.
- `npm run test:e2e` builds every workspace, starts the in-process KPS peers,
  and drives headless Chromium and Firefox (`BROWSERS` narrows the list).

To measure stream throughput through the sandbox, build, then run
`npm --prefix browser-harness run bench:browser`. It times a streamed response
body in Chromium, Firefox, and WebKit, and a KPS echo in Chromium, and prints
MB/s with no pass or fail. WebKit also needs
`npx playwright install --with-deps webkit`. The header of
[`browser-harness/test/throughput.browser.mjs`](browser-harness/test/throughput.browser.mjs)
lists the variables that size the runs.

The KPS peers run on this repository's patched copy of `@kpstreams/server` ([`third_party/kpstreams-server`](third_party/kpstreams-server), described in [`third_party/PATCHES.md`](../third_party/PATCHES.md)), so the test runs on any OS. Where `@infisical/quic` has a native build (Linux), each peer serves WebRTC and QUIC on one port behind the package's relay. Elsewhere it serves WebRTC alone, which is all a browser dials. The peers listen on the machine's first external IPv4 address, because Firefox leaves the loopback interface out of WebRTC.

The same peers, serving QUIC, also test the KPS client in the `anon-rpc` crate (quinn) against the Node server's QUIC (quiche). The tests cover streams, datagrams, a pin mismatch, and every §4.2 bundle route. They need QUIC, so they run on Linux only. To run them, install the workspaces and the KPS server as the previous section shows, then run the following from the repository root:

```sh
cargo test -p anon-rpc --lib kps_interop -- --ignored
```

Among its checks, the end-to-end test ([`test/run-e2e.mjs`](test/run-e2e.mjs)) asserts the following:

- The iframe is null-origin (`sandbox="allow-scripts"`), per §6.
- A plain `worker.fetch` call passes through the boundary and returns the
  body.
- A fetch with an `x-kps-addr: <addr>` header travels over a real KPS stream to the
  in-process echo peer and the bytes round-trip, which proves the bridged
  transport.

The §4 integrity path runs in full: the mock specifier returns ABI-encoded
`workerHash()` and `workerResolvers()` results, and the harness fetches the
bundle and rejects it unless `keccak256(bytes)` matches.
