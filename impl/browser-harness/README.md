# @0xbow/anon-rpc-rs-browser-harness

A browser harness for [anon-rpc](https://github.com/ethereum/anon-rpc),
a standard that lets a wallet or application make **anonymized RPC requests**
by running hash-pinned anon-client code inside a sandboxed worker.

Implements the [anon-rpc specification](../../SPEC.md)
version **0.3.2**. (The package version is kept `>=` the implemented spec
version; a package release without a spec change bumps past it.)

The harness:

- resolves the anon-client bundle from an onchain specifier contract, over
  `https:` or over KPS itself through `kps:` resolver entries (SPEC §4.1–4.2),
  and verifies `keccak256(bytes) == workerHash()` before executing a single
  byte (trust the hash, not the URL);
- runs it in a **Web Worker inside a null-origin sandboxed iframe**, with no
  ambient access to your DOM, storage, cookies, or keys;
- grants it a small, explicit capability API: inbound fetch calls, a
  [KPS](https://ethereum.github.io/kps/) key-pinned transport
  (bridged so the worker never touches WebRTC), persistent storage
  (IndexedDB on the host origin, namespaced per specifier), and logging;
- hands you back one thing: an anonymized `fetch`.

## Install

The package is an asset of this repository's GitHub releases. The repository is private, so downloading it with [`gh`](https://cli.github.com/) needs an account with read access to it. Download it into `vendor/`:

```sh
gh release download v0.4.0-alpha.3 --repo 0xbow-io/anon-rpc-rs --dir vendor --pattern '0xbow-anon-rpc-rs-browser-harness-0.4.0-alpha.3.tgz'
```

Then depend on the tarball. npm, pnpm, Yarn 4 (with `nodeLinker: node-modules` in `.yarnrc.yml`) and Bun all read the same entry:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-browser-harness": "file:./vendor/0xbow-anon-rpc-rs-browser-harness-0.4.0-alpha.3.tgz"
  }
}
```

## Use

```ts
import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-browser-harness";

const worker = new AnonRpcWorker({
  // The IWorkerSpecifier contract identifying the anon-client by hash.
  address: "0x…",
  // Optional: structured-cloneable value delivered to the worker as
  // `anonRpcWorker.config`. Opaque to the harness; schema is the worker's.
  config: { network: "mainnet" },
  // Bootstrap provider used only to read the specifier (breaks the circular
  // "need the chain to reach the chain" dependency).
  preExisting: { rpcProvider },
});

// Optional: wait for the worker to report that it is ready. Fetch calls
// made before then are buffered.
// await worker.ready;

// A standard fetch, routed through the sandboxed anon-client.
// It is this-bound, so passing it around as a free function is fine.
const res = await worker.fetch("https://rpc.example/", {
  method: "POST",
  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_blockNumber" }),
});

worker.close(); // tears down the iframe and worker
```

### Tor

`AnonRpcWorker.tor` starts the tor-js worker, a Tor client compiled to
WebAssembly, from its specifier on mainnet:

```ts
const worker = AnonRpcWorker.tor({
  // Required: the KPS gateways that relay Tor traffic, as
  // "<ip>:<port>:<certhash>". There is no default gateway.
  gateways: ["152.236.3.22:12298:uEiCH0VdbhryzJcMtCfB0vLA4sOvHdQ4hq5w7CopcwU59bQ"],
  rpcProvider,
  // iframeUrl: optional, as for the constructor.
});
```

`AnonRpcWorker.tor()` is shorthand for
`new AnonRpcWorker(knownWorkerInit("tor-js", { rpcProvider, config: { gateways }, iframeUrl }))`,
so it also checks that `rpcProvider` is on mainnet (see below). The gateway above is a
demonstration relay of limited capacity; run your own for anything real.
Native platforms run no WebAssembly, so their packages construct Tor
differently: the Rust crate and the Swift, Kotlin, React Native (on iOS and
Android), Flutter, and Node packages use a native Tor client through their own `tor` constructor.

### Nym, Nox, and the other published workers

`KNOWN_WORKERS` lists the workers in
[`adopters.json5`](../../adopters.json5) (passthrough, tor-js, Nym, and Nox)
with each one's specifier and the chain it is published on. `knownWorkerInit`
turns a name into a `WorkerInit`:

```ts
import { AnonRpcWorker, knownWorkerInit } from "@0xbow/anon-rpc-rs-browser-harness";

// Nym is published on mainnet, Nox on Sepolia. Neither requires config; Nym
// takes a longer DNS budget than its default (see below).
const nym = new AnonRpcWorker(
  knownWorkerInit("nym", { rpcProvider: mainnetProvider, config: { dnsTimeoutMs: 20000 } }),
);
const nox = new AnonRpcWorker(knownWorkerInit("nox", { rpcProvider: sepoliaProvider }));

// Either one carries calls to any chain: the specifier's chain is only where
// the bundle's identity is read.
await nox.fetch("https://ethereum-rpc.publicnode.com", { method: "POST", body });
```

The list is data, not behavior: the harness boots every worker the same way.
`kind` is `"reference"` for passthrough, which does not anonymize. A required
config key has no default (tor-js needs `gateways`), and `knownWorkerInit`
throws a `TypeError` without it. Nym's bundle is about 18 MB and its mixnet
takes several seconds to join; Nox's is about 2 MB. Nym's default DNS budget
is too short on Android Chrome, its first call to each host can take half a
minute, and a Nym worker can boot onto a route that carries nothing; see
[Networks and runtimes](../../docs/integrate-wallet.md#networks-and-runtimes)
in the integration guide.

#### The specifier's chain

`WorkerInit.specifierChainId` names the chain the specifier contract is
published on, which is the chain `rpcProvider` must answer for.
`knownWorkerInit` sets it. With it set, the harness asks `rpcProvider` for
`eth_chainId` before the §4 reads and fails `ready` with a
`SpecifierChainError` (`expectedChainId`, `actualChainId`) on any other answer,
without reading the specifier. On another chain the same address may hold no
contract, or one pinning different code. It does not limit the chains the
worker's fetches reach. It is an extension of this harness; SPEC.md §5 does
not define it, and without it the harness asks for no chain id.

### Collect the worker's logs

A worker's §13 `log` calls go to the console unless you collect them. Pull them
with `acceptLog()` (SPEC §5, §13.1) and they stop being echoed there:

```ts
for (;;) {
  // Resolves with the next entry; waits when there is none. Rejects once the
  // worker has failed or closed AND its retained entries are drained, so the
  // lines explaining a failure arrive before the rejection does.
  const { level, args } = await worker.acceptLog();
  render(level, args);
}
```

Entries are retained from the moment the worker starts, so a line logged
during boot is still there when you first ask. The buffer is bounded (1000
entries) and drops the oldest beyond that; §13.1 makes this the one place a
harness may lose a log call it has already accepted.

### Strict Content Security Policies

By default the harness builds its null-origin iframe with `srcdoc` and an inline
bootstrap script, which needs nothing from you. If your page's CSP omits
`'unsafe-inline'` for `script-src`, that bootstrap will not run: a `srcdoc`
document inherits the embedder's policy, and a policy can only be tightened
from within a document, never relaxed. The symptom is a `ready` that never
settles, plus a CSP violation in the console.

Serve the harness's bootstrap page yourself and point `iframeUrl` (SPEC §5) at
it:

```ts
new AnonRpcWorker({ address, preExisting, iframeUrl: "/anon-rpc-iframe.html" });
```

The page needs only the harness's own bootstrap script, which the package
exports as `@0xbow/anon-rpc-rs-browser-harness/iframe-boot.js`
(`dist/iframe-boot.js`). Serve it from your own origin, here as
`/anon-rpc-iframe.js`:

```html
<!doctype html><meta charset="utf-8"><script src="/anon-rpc-iframe.js"></script>
```

The harness still applies `sandbox="allow-scripts"` itself, so the document is
placed at an opaque origin whichever route it came from, and §6 requires the URL
to be same-origin with your page. A cross-origin bootstrap would hand the
isolation boundary to a third party, so the harness rejects one.

On Firefox, allow `data:` in the bootstrap page's `script-src` wherever a policy
applies there: Firefox refuses `importScripts(blob:)` in an opaque-origin
worker, so the harness loads the verified bundle from a `data:` URL instead (it
detects this; other browsers keep using `blob:`).

For MV3 browser extensions this is not optional and the page must additionally
be declared in the manifest's `sandbox.pages`;
[`@0xbow/anon-rpc-rs-browser-extension-harness`](../browser-extension-harness) packages
all of that.

## Browser support

The harness needs Chrome 100, Firefox 100, or Safari 15.4 (iOS 15.4) or later:
those versions add `AbortSignal.throwIfAborted`, `WritableStream` and
`Object.hasOwn`, the newest platform features it uses. Stream bytes, for KPS
streams and for streamed request and response bodies, cross the sandbox
boundary as messages rather than as transferred streams, so browsers that
cannot transfer a stream (Safari before 27) run every worker.

Tested with Chromium 153, Firefox 155 and WebKit 26.6 (Playwright), Safari
27.0.1 on macOS, and Safari on iOS 26.4 and 26.5 (Simulator): Nym, Nox and
tor-js boot and carry calls in each. Older versions down to the floor are not
tested.

## Notes

- Browser-only: the isolation model is a null-origin iframe and the KPS
  transport runs over WebRTC. Node applications use
  [`@0xbow/anon-rpc-rs-node`](../../packages/node/) instead.
- The worker-facing capability API (`anonRpcWorker`) and all conformance
  requirements are defined in the
  [specification](../../SPEC.md).
  A template anon-client to copy lives in
  [`impl/passthrough-worker`](../passthrough-worker/).
- Status: prototype-grade reference implementation of a draft spec; interfaces
  track the spec and may change.

## License

MIT © Ethereum Foundation
