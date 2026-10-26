# anon-rpc reference implementation

A working prototype of the [anon-rpc](../SPEC.md) harness and a conforming
worker, as seven npm workspaces:

- [harness-core/](harness-core/): the harness code that does not depend on
  where a harness runs (spec types, §4 verification, the call and log
  queues, §9.4 plain values), released as
  `@0xbow/anon-rpc-rs-harness-core` and pinned exactly by both harnesses.
- [browser-harness/](browser-harness/): the wallet-side runtime (the §3.1
  conformance target), released as
  `@0xbow/anon-rpc-rs-browser-harness`.
- [passthrough-worker/](passthrough-worker/): the minimal template worker
  (the §3.2 conformance target): a pure fetch passthrough. **Copy that
  directory to write your own anon-client**; it deliberately copies the
  worker-facing spec types instead of importing them, so it stands alone.
  Not published: workers are distributed by content hash through specifier
  resolvers (§4), not npm.
- [test-worker/](test-worker/): the worker the end-to-end test drives. It exercises the
  wider capability surface (KPS routing, persistent storage) on top of the
  passthrough behavior.
- [browser-extension-harness/](browser-extension-harness/): the browser
  harness packaged for MV3 browser extensions, released as
  `@0xbow/anon-rpc-rs-browser-extension-harness`.
- [demo-extension/](demo-extension/): the balance-watcher demo built as an
  MV3 extension on that package.
- [site/](site/): the Vocs documentation site, with a live
  balance-watcher demo of the browser harness.

The onchain half of §4, the `WorkerSpecifier` reference contract and the
`anon-rpc-specifier` tool that publishes a worker with it, lives in
[crates/anon-rpc-specifier](../crates/anon-rpc-specifier/).

The harness runs hash-pinned worker code inside a Web Worker in a null-origin
sandboxed iframe (§6), and exposes the `AnonRpcWorkerApi` capability surface
(§7–§13) across the `postMessage` boundary, including a **real KPS transport**
([`@kpstreams/webrtc-client`](https://www.npmjs.com/package/@kpstreams/webrtc-client),
from [KPS](https://ethereum.github.io/kps/), in a patched copy that
[`third_party/PATCHES.md`](../third_party/PATCHES.md) describes) bridged from
the host to the worker.

## Architecture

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

The capability port carries a small request/response + event RPC
([browser-harness/src/protocol.ts](browser-harness/src/protocol.ts)). Stream
bytes, for KPS streams and streamed call bodies, cross through the stream relay
([browser-harness/src/stream-relay.ts](browser-harness/src/stream-relay.ts)):
the side holding a stream answers the other side's reads and writes, one chunk
per call, with a few reads kept in flight (about 1 MiB) for a relayed
readable, so backpressure reaches the real stream; Safari before 27 cannot
transfer a stream over the `MessagePort` at all. Lifecycle calls (`closeWrite`,
`cancelRead`, …) round-trip as RPC. This is why the worker never needs WebRTC
itself: the harness owns the transport.

### Source map

| File | Role |
| --- | --- |
| [`harness-core/src/spec-types.ts`](harness-core/src/spec-types.ts) | Spec type surface (§5, §7–§13), shared by every harness: re-exports [`host-types.ts`](harness-core/src/host-types.ts) and [`worker-types.ts`](harness-core/src/worker-types.ts); `cargo xtask generate` copies `worker-types.ts` into the workers |
| [`harness-core/src/specifier.ts`](harness-core/src/specifier.ts) | §4: specifier read (`eth_call` + ABI decode) + keccak verify; `kps:` entries injected by a harness that has KPS |
| [`harness-core/src/call-queue.ts`](harness-core/src/call-queue.ts), [`log-queue.ts`](harness-core/src/log-queue.ts) | §8 inbound-call queue, §13.1 log retention |
| [`harness-core/src/plain-values.ts`](harness-core/src/plain-values.ts), [`plain-value.ts`](harness-core/src/plain-value.ts) | §9.4 plain values and §9.1 forwarded init entries, copied from the Node package's; a JSON encoding of plain values for JSON-only hops |
| [`harness-core/src/errors.ts`](harness-core/src/errors.ts) | §12 error marshalling across every harness boundary |
| [`browser-harness/src/protocol.ts`](browser-harness/src/protocol.ts) | `PortRpc`: request/response + events + transfer + cross-boundary abort |
| [`browser-harness/src/stream-relay.ts`](browser-harness/src/stream-relay.ts) | Stream relay: byte streams across the port, a chunk per call, read ahead within a bounded window, with backpressure |
| [`browser-harness/src/host/AnonRpcWorker.ts`](browser-harness/src/host/AnonRpcWorker.ts) | Host class (§5): boot, iframe, fetch/acceptCall queue, storage, log |
| [`browser-harness/src/host/kps-bridge-host.ts`](browser-harness/src/host/kps-bridge-host.ts) | Host side of KPS, using real `@kpstreams/webrtc-client` (patched copy in `kps-client/`) |
| [`browser-harness/src/host/idb-storage.ts`](browser-harness/src/host/idb-storage.ts) | §11 storage backend: IndexedDB, namespaced per specifier address (memory fallback) |
| [`browser-harness/src/iframe/iframe-boot.ts`](browser-harness/src/iframe/iframe-boot.ts) | Null-origin iframe: spawns worker, relays port |
| [`browser-harness/src/worker/worker-runtime.ts`](browser-harness/src/worker/worker-runtime.ts) | Harness code in the Worker: builds `anonRpcWorker`, loads bundle |
| [`browser-harness/src/worker/anon-rpc-worker-api.ts`](browser-harness/src/worker/anon-rpc-worker-api.ts) | Worker-side capability proxies |
| [`passthrough-worker/src/passthrough-worker.ts`](passthrough-worker/src/passthrough-worker.ts) | The minimal §3.2 worker template: pure fetch passthrough (own copy of the worker-facing types) |
| [`test-worker/src/test-worker.ts`](test-worker/src/test-worker.ts) | End-to-end test worker: passthrough + `kps+echo://` routing + persisted call counter |
| [`crates/anon-rpc-specifier/contract/src/WorkerSpecifier.sol`](../crates/anon-rpc-specifier/contract/src/WorkerSpecifier.sol) | §4 reference specifier contract (owner-updatable, renounceable) |
| [`crates/anon-rpc-specifier`](../crates/anon-rpc-specifier/) | `anon-rpc-specifier`: publish a worker onchain: hash, verify resolvers, deploy, read back |

## Prerequisites

- Node 22.15 or later (CI uses Node 24). Everything KPS comes from npm or this
  repository: the harness carries `@kpstreams/webrtc-client`, and the
  end-to-end test runs its peers in-process on `@kpstreams/server`, so you need
  no Go toolchain or [KPS](https://github.com/ethereum/kps) checkout.
- [Foundry](https://getfoundry.sh)'s `anvil` and the Rust toolchain only for
  the site smoke test, which deploys a specifier on a local chain with
  `anon-rpc-specifier`; it skips when `anvil` is absent.
- Playwright's Chromium and Firefox for the browser tests: run
  `npx playwright install --with-deps chromium firefox` once.

Run the commands on this page from the `impl/` directory unless a step names another directory.

## Build and test

```sh
npm install
npm run build
npm run typecheck
npm test
npm run test:e2e
```

- `npm install` installs every workspace.
- `npm run build` builds every workspace: the harnesses, the worker bundles,
  the demo extension, and the site.
- `npm run typecheck` builds every workspace, then runs `tsc --noEmit` in each.
- `npm test` runs each workspace's tests: the browser harness's unit tests
  (`node --test`), the Chromium tests of the browser extension harness and the
  demo extension, and the site smoke test.
- `npm run test:e2e` builds every workspace, starts the in-process KPS peers,
  and drives headless Chromium and Firefox (`BROWSERS` narrows the list).

`npm --prefix browser-harness run bench:browser`, after a build, measures
stream throughput through the sandbox: a streamed response body in Chromium,
Firefox, and WebKit, and a KPS echo in Chromium. It prints MB/s and has no
pass or fail; the header of
[`browser-harness/test/throughput.browser.mjs`](browser-harness/test/throughput.browser.mjs)
lists the variables that size the runs.

The KPS peers run on this repository's patched copy of `@kpstreams/server` ([`third_party/kpstreams-server`](third_party/kpstreams-server), described in [`third_party/PATCHES.md`](../third_party/PATCHES.md)), so the test runs on any OS. Where `@infisical/quic` has a native build (Linux), each peer serves WebRTC and QUIC on one port behind the package's relay; elsewhere it serves WebRTC alone, which is all a browser dials. The peers listen on the machine's first external IPv4 address, because Firefox leaves the loopback interface out of WebRTC.

The same peers, serving QUIC, test the native packages' KPS client (Rust, quinn) against the Node server's QUIC (quiche): streams, datagrams, a pin mismatch, and every §4.2 bundle route. That needs QUIC, so it runs on Linux, after `npm ci` here, from the repository root:

```sh
cargo test -p anon-rpc --lib kps_interop -- --ignored
```

The end-to-end test ([`test/run-e2e.mjs`](test/run-e2e.mjs)) asserts, among other checks, that:

1. the iframe is null-origin (`sandbox="allow-scripts"`), per §6;
2. a plain `worker.fetch()` passes through the boundary and returns the body;
3. a `kps+echo://<addr>` fetch is routed over a **real KPS stream** to the
   in-process echo peer and the bytes round-trip, proving the bridged
   transport.

The §4 integrity path is real: the mock specifier returns an ABI-encoded
`workerHash()`/`workerResolvers()`, the harness fetches the bundle and rejects
it unless `keccak256(bytes)` matches.
