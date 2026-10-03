# anon-rpc reference implementation

A working prototype of the [anon-rpc](../SPEC.md) harness and a conforming
worker, as six npm workspaces:

- [browser-harness/](browser-harness/): the wallet-side runtime (the §3.1
  conformance target), published as
  [`@0xbow-io/anon-rpc-rs-browser-harness`](https://github.com/0xbow-io/anon-rpc-rs/pkgs/npm/anon-rpc-rs-browser-harness).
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
  harness packaged for MV3 browser extensions, published as
  [`@0xbow-io/anon-rpc-rs-browser-extension-harness`](https://github.com/0xbow-io/anon-rpc-rs/pkgs/npm/anon-rpc-rs-browser-extension-harness).
- [demo-extension/](demo-extension/): the balance-watcher demo built as an
  MV3 extension on that package.
- [site/](site/): the Vocs documentation site, with a live
  balance-watcher demo of the browser harness.

The on-chain half of §4, the `WorkerSpecifier` reference contract and the
`anon-rpc-specifier` tool that publishes a worker with it, lives in
[crates/anon-rpc-specifier](../crates/anon-rpc-specifier/).

The harness runs hash-pinned worker code inside a Web Worker in a null-origin
sandboxed iframe (§6), and exposes the `AnonRpcWorkerApi` capability surface
(§7–§13) across the `postMessage` boundary, including a **real KPS transport**
([`@kpstreams/webrtc-client`](https://www.npmjs.com/package/@kpstreams/webrtc-client),
from [KPS](https://ethereum.github.io/kps/)) bridged
from the host to the worker.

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
([browser-harness/src/protocol.ts](browser-harness/src/protocol.ts)). KPS stream byte flow rides **transferred**
WHATWG `ReadableStream`/`WritableStream` objects (transferable streams, per the
Streams standard: the browser carries them over the `MessagePort`), so
backpressure is handled by the platform pipe and only
lifecycle calls (`closeWrite`, `cancelRead`, …) round-trip as RPC. This is why
the worker never needs WebRTC itself: the harness owns the transport.

### Source map

| File | Role |
| --- | --- |
| [`browser-harness/src/spec-types.ts`](browser-harness/src/spec-types.ts) | Spec type surface (§5, §7–§13): re-exports [`host-types.ts`](browser-harness/src/host-types.ts) and [`worker-types.ts`](browser-harness/src/worker-types.ts); `cargo xtask generate` copies `worker-types.ts` into the workers |
| [`browser-harness/src/protocol.ts`](browser-harness/src/protocol.ts) | `PortRpc`: request/response + events + transfer + cross-boundary abort |
| [`browser-harness/src/protocol-wire.ts`](browser-harness/src/protocol-wire.ts) | The RPC frames and error marshalling, which `cargo xtask generate` copies into the extension harness |
| [`browser-harness/src/host/AnonRpcWorker.ts`](browser-harness/src/host/AnonRpcWorker.ts) | Host class (§5): boot, iframe, fetch/acceptCall queue, storage, log |
| [`browser-harness/src/host/specifier.ts`](browser-harness/src/host/specifier.ts) | §4: specifier read (`eth_call` + ABI decode) + keccak verify |
| [`browser-harness/src/host/kps-bridge-host.ts`](browser-harness/src/host/kps-bridge-host.ts) | Host side of KPS, using real `@kpstreams/webrtc-client` |
| [`browser-harness/src/host/idb-storage.ts`](browser-harness/src/host/idb-storage.ts) | §11 storage backend: IndexedDB, namespaced per specifier address (memory fallback) |
| [`browser-harness/src/iframe/iframe-boot.ts`](browser-harness/src/iframe/iframe-boot.ts) | Null-origin iframe: spawns worker, relays port |
| [`browser-harness/src/worker/worker-runtime.ts`](browser-harness/src/worker/worker-runtime.ts) | Harness code in the Worker: builds `anonRpcWorker`, loads bundle |
| [`browser-harness/src/worker/anon-rpc-worker-api.ts`](browser-harness/src/worker/anon-rpc-worker-api.ts) | Worker-side capability proxies |
| [`passthrough-worker/src/passthrough-worker.ts`](passthrough-worker/src/passthrough-worker.ts) | The minimal §3.2 worker template: pure fetch passthrough (own copy of the worker-facing types) |
| [`test-worker/src/test-worker.ts`](test-worker/src/test-worker.ts) | End-to-end test worker: passthrough + `kps+echo://` routing + persisted call counter |
| [`crates/anon-rpc-specifier/contract/src/WorkerSpecifier.sol`](../crates/anon-rpc-specifier/contract/src/WorkerSpecifier.sol) | §4 reference specifier contract (owner-updatable, renounceable) |
| [`crates/anon-rpc-specifier`](../crates/anon-rpc-specifier/) | `anon-rpc-specifier`: publish a worker on-chain: hash, verify resolvers, deploy, read back |

## Prerequisites

- Node 22.15 or later (CI uses Node 24). Everything KPS comes from npm: the
  harness uses `@kpstreams/webrtc-client`, and the end-to-end test runs its
  echo peer in-process with `@kpstreams/server`, so you need no Go toolchain
  or [KPS](https://github.com/ethereum/kps) checkout.
- [Foundry](https://getfoundry.sh)'s `anvil` and the Rust toolchain only for
  the site smoke test, which deploys a specifier on a local chain with
  `anon-rpc-specifier`; it skips when `anvil` is absent.
- Playwright's Chromium for the browser tests: run
  `npx playwright install --with-deps chromium` once.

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
- `npm run test:e2e` builds every workspace, starts the in-process KPS echo
  peer, and drives headless Chromium.

The KPS echo peer's QUIC library, `@infisical/quic`, publishes native builds for Linux (x64 and arm64) only, so on macOS or Windows run the end-to-end test against the committed tree in a Linux container, from the repository root:

```sh
git archive HEAD | docker run --rm -i -w /work node:24-bookworm \
  bash -c 'tar -x && cd impl && npm ci &&
    npx playwright install --with-deps chromium && npm run test:e2e'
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
