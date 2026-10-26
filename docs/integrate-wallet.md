# Integrate a wallet or app

anon-rpc makes your RPC requests anonymous by giving you an anonymized
`fetch` function.

The specific machinery needed for any particular anonymizing network runs
inside a sandbox to reduce the risk for your users and make it easier to
switch networks.

Your app sets up that sandbox and communicates with the worker inside it.
You can implement that yourself, or use
`@0xbow/anon-rpc-rs-browser-harness`, a library that runs inside your app.

To implement the sandbox yourself, follow the [specification](../SPEC.md).
To use the harness, read on.

## Install

The package and the harness core it depends on are assets of this repository's GitHub releases. The repository is private, so downloading them with [`gh`](https://cli.github.com/) needs an account with read access to it. Download both into `vendor/`:

```sh
gh release download v0.4.0-alpha.7 --repo 0xbow-io/anon-rpc-rs --dir vendor --pattern '0xbow-anon-rpc-rs-browser-harness-0.4.0-alpha.7.tgz'
gh release download v0.4.0-alpha.7 --repo 0xbow-io/anon-rpc-rs --dir vendor --pattern '0xbow-anon-rpc-rs-harness-core-0.4.0-alpha.7.tgz'
```

Then depend on the package's tarball, and resolve its harness core dependency from its tarball with the override field your package manager reads: `overrides` for npm and Bun, as below, `pnpm.overrides` for pnpm, and `resolutions` for Yarn 4 (with `nodeLinker: node-modules` in `.yarnrc.yml`):

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-browser-harness": "file:./vendor/0xbow-anon-rpc-rs-browser-harness-0.4.0-alpha.7.tgz"
  },
  "overrides": {
    "@0xbow/anon-rpc-rs-harness-core": "file:./vendor/0xbow-anon-rpc-rs-harness-core-0.4.0-alpha.7.tgz"
  }
}
```

The package runs in browsers only: the sandbox is a null-origin iframe, and
the built-in [KPS](https://ethereum.github.io/kps/) transport runs over
WebRTC. For a Manifest V3 browser extension, use
[`@0xbow/anon-rpc-rs-browser-extension-harness`](../impl/browser-extension-harness/).
For native apps, see [Native platforms](#native-platforms).

## Quick start

<!--WORKER_PICKER:START-->

```ts
import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-browser-harness";

const worker = new AnonRpcWorker({
  // The anonymizing network's specifier contract, on mainnet.
  address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
  // Its chain: rpcProvider's eth_chainId is checked against it first.
  specifierChainId: 1,

  // Optional, network-defined (see the network's docs for its schema).
  // Delivered to the worker as-is; the harness never interprets it.
  config: undefined,

  preExisting: {
    // Used ONCE, to read the specifier contract. This breaks the circular
    // "need the chain to reach the chain" dependency. Any EIP-1193-style
    // provider works:
    rpcProvider: {
      request: ({ method, params }) => myExistingProvider.request({ method, params }),
    },
  },
});

// Optional: fetch calls made before readiness are buffered, not dropped.
// await worker.ready;

// A standard fetch, routed through the sandboxed worker.
const res = await worker.fetch("https://rpc.example/", {
  method: "POST",
  headers: { "content-type": "application/json" },
  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_blockNumber", params: [] }),
});
const { result } = await res.json();

worker.close(); // tears down the sandbox
```

The address above is the passthrough worker, which fulfills calls with an
ordinary `fetch`. It exercises the sandbox and hash pinning without
anonymizing anything. Every deployment we know of, and the config each one
expects, is listed in
[adopters.json5](https://github.com/0xbow-io/anon-rpc-rs/blob/main/adopters.json5);
the [live demo](https://0xbow-io.github.io/anon-rpc-rs/demo/) runs any of
them.

<!--WORKER_PICKER:END-->

`worker.fetch` is this-bound: pass it as a free function to anything that
accepts a custom `fetch` or transport (a viem `custom` transport, an ethers
`FetchRequest` `getUrlFunc`, or your own JSON-RPC wrapper).

## Per-call options

`anonOptions` passes options to the worker rather than the destination:

```ts
await worker.fetch(url, { method: "POST", body, anonOptions: { isolationKey: accountId } });
```

`isolationKey` asks that calls under different keys not be linkable to one
another, such as one key per account. Support varies: check what your
network does with this key if it's important to you. Any other key of
`fetch`'s `init` reaches the worker too, as a plain value (SPEC §9.1, §9.4);
a value that is not plain rejects the `fetch` with a `TypeError`.

## What happens when you construct the worker

1. The harness calls `workerHash()` and `workerResolvers()` on the specifier
   contract through your bootstrap provider.
2. It fetches the worker bundle from the resolvers (`https:` URLs, or `kps:`
   entries served over KPS itself) and **only executes bytes whose
   `keccak256` equals the pinned hash**. Resolvers, CDNs, and mirrors are
   untrusted; the hash is the identity.
3. The bundle runs in a Web Worker inside a sandboxed null-origin iframe. Its
   entire platform is a small capability API: inbound `fetch` calls, the KPS
   transport, storage scoped to this specifier address, and logging. It has no
   ambient access to your page.

## The trust model, honestly

- **You are trusting the onchain hash**, that is, whoever controls the
  specifier contract. The code itself is auditable: anyone can rebuild the
  network's published bundle and check the hash.
- **Your bootstrap provider is trusted for one read.** The `workerHash()`
  value arrives through it, and a lying bootstrap RPC could point you at
  different code. Use the provider you already rely on. Note that this one
  read is *not* anonymized (it happens before the worker exists); it
  reveals only that you're reading a specifier contract.
- **The sandbox reduces the worker's reach; it doesn't eliminate trust.**
  The worker can't touch keys, cookies, or the DOM, and the pinned hash
  rules out silent substitution. But it holds the same position as any RPC
  endpoint: it sees every request routed through it (including signed
  transactions before broadcast), and it produces the responses your
  application acts on, so a malicious worker can observe, censor, or lie.
  Choosing a network is still a trust decision; the sandbox narrows the
  blast radius, and the hash makes what you're trusting auditable.

## Errors and lifecycle

`worker.ready` rejects, and all pending and future `fetch` calls fail, when
the worker can't be started or has failed:

- no resolver yielded bytes matching the pinned hash;
- the worker crashed (uncaught errors are unrecoverable by design);
- the worker **declined**: a worker can call `signalFailed({ code, message })`
  (bad config, unreachable network, unsupported platform). The error reaching
  you carries the network-defined `code`:

```ts
import { RpcError } from "@0xbow/anon-rpc-rs-browser-harness";

try {
  await worker.ready;
} catch (e) {
  if (e instanceof RpcError && e.code === "unsupported-chain") {
    // branch on code; message text is diagnostic only
  }
}
```

Individual `fetch` calls reject with `RpcError` (carrying the worker's error
`name` and `code`) or with standard `AbortError` when you abort through
`init.signal`, the same contract as native `fetch`.

Practical notes:

- One `AnonRpcWorker` per network, long-lived; don't construct per request.
- Calls made before `ready` resolves are buffered in order, so you can fire
  immediately after construction.
- `close()` fails anything in flight and releases the iframe and the worker. Create a
  fresh instance to reconnect.
- The worker gets IndexedDB-backed storage namespaced to the specifier
  address (it persists across reloads); it can't read any other namespace.
- To collect the worker's log entries, call `worker.acceptLog()` in a loop.
  From the first call, the harness stops echoing them to the console.
- A specifier is read on the chain it is published on, which need not be
  the chain your calls go to: Nox is published on Sepolia and carries
  mainnet calls. Set `specifierChainId` (or build the init with
  `knownWorkerInit`) and the harness checks `rpcProvider`'s `eth_chainId`
  first, failing with a `SpecifierChainError` instead of reading the
  address on the wrong chain. The native packages take the same
  `specifierChainId` and fail `ready` with `protocol-error`.
- A specifier's owner can change the code it pins. To run only the bundle
  you have reviewed, set `expectedWorkerHash` to its hash: the harness
  compares it with `workerHash()` before fetching anything and fails with a
  `WorkerHashMismatchError` (`protocol-error` in the native packages) when
  they differ.
- Workers of one specifier in one page share their boot: the chain check
  and the specifier reads are made once per `rpcProvider` object, and the
  verified bundle once per hash, for the life of the page. A failed read is
  not kept. A worker started later sees a changed specifier only through a
  new provider object or after a reload.

## Networks and runtimes

Each published worker, and where it runs. A worker runs where its bundle's
needs are met; the harness does not adapt one to a runtime that lacks them.

| Worker | Anonymizes | Specifier chain | Config | Web page | Extension, Chromium | Extension, Firefox | Native packages |
| --- | --- | --- | --- | --- | --- | --- | --- |
| passthrough | No (reference) | mainnet | none | Runs | Runs | Runs | Runs |
| tor-js | Tor | mainnet | `gateways`, no default | Runs (Chromium, Firefox) | Runs | Runs | Does not run (needs `WebAssembly`); `tor()` uses Arti instead |
| Nym | Nym mixnet | mainnet | none | Runs (Chromium, Firefox) | Runs | Runs | Does not run (needs `Worker`) |
| Nox | Sphinx mixnet over KPS | Sepolia | none | Runs (Chromium, Firefox) | Runs | Runs | Does not run (needs `WebAssembly`) |

Nym takes no required config. Two Nym behaviours need handling in your
app:

- The first call to each new host is slow. It resolves the name, then opens
  TCP and TLS across the mixnet, which took 16 to 35 s per host on Android
  Chrome; a warm route answers in about a second. Timeouts of 5 or 10 s
  aborted each of those cold calls, so allow for route setup in your
  timeouts while Nym is selected.
- A worker keeps the gateway and exit it picks at boot, and it does not fail
  when that route stops carrying traffic. In 79 fresh boots on desktop
  Chromium and Android Chrome, 7 drew a route that failed every call. A new
  worker selects its route again, and `ReplacingWorker` starts one for you
  (see
  [Replace a worker whose route fails](../impl/browser-harness/README.md#replace-a-worker-whose-route-fails)
  in the browser harness README).
- Each worker is a separate client with its own memory, CPU, and route. On
  an Android Chrome emulator each added 120 to 250 MB, and each Nym worker's
  cover traffic took about a quarter of the 4-vCPU device even when idle, so
  four left no headroom for first calls. `WorkerPool` keeps one worker per
  isolation group within a budget you set; for Nym on phones, start from a
  `maxWorkers` of half `navigator.hardwareConcurrency` (at least 1) and an
  `idleCloseMs` of 60 to 120 s (see
  [Run isolation groups under a worker budget](../impl/browser-harness/README.md#run-isolation-groups-under-a-worker-budget)).
- A worker can keep identities apart inside itself when it acts on an
  isolation key: pass `anonOptions.isolationKey` in `fetch`'s `init`
  (SPEC §9.3), one key per identity, such as an account or an operation with
  its receipt polls.
  The native `tor()` worker reads it, and calls with different keys never
  share a circuit or a connection. The tor-js bundle pinned today (0.4.3)
  does not read it, so on the web keep each identity in its own group until
  the pinned bundle does. A worker that does not define the key ignores it,
  so pass it only to a worker whose bundle hash you require.

In a Firefox extension the worker lives in the event page, which Firefox
suspends 30 seconds after the extension's last event. The harness keeps the
page loaded while a worker boots and while a call waits for its response; a
response body still streaming after that, and an idle worker, go with the
page, and the worker boots again on next use (see
[Firefox](../impl/browser-extension-harness/README.md#firefox) in the
extension harness README).

Native packages run bundles in a QuickJS sandbox with no `WebAssembly` and
no `Worker`, so these workers fail `ready` there rather than running
partially. `AnonRpcWorker.tor()` on a native platform is Arti, a separate
native Tor client: it is not the tor-js worker, and no package substitutes
it for a worker you selected by address.

## Native platforms

Native apps get the same `AnonRpcWorker` from packages over the Rust crate
[`anon-rpc`](../crates/anon-rpc/), which runs the hash-pinned worker bundle
in an embedded sandbox, or sends requests over a native Tor client with
`AnonRpcWorker.tor()`:

- [Swift](../packages/swift/) for iOS and macOS, and
  [Kotlin](../packages/kotlin/) for Android.
- [React Native](../packages/react-native/), with the API above name for
  name on iOS and Android and this harness itself on web.
- [Flutter](../packages/flutter/), with a `package:http` client.
- [Node](../packages/node/), with the API above name for name and streaming
  bodies.

Each package's README starts from the same passthrough specifier as the
quick start above.

## Try it

The [live demo](https://0xbow-io.github.io/anon-rpc-rs/demo/) is this
exact integration: paste a bootstrap RPC URL and a specifier address, and
watch an ETH balance stream through the sandboxed worker.

Shipped it? Add yourself to
[`adopters.json5`](https://github.com/0xbow-io/anon-rpc-rs/blob/main/adopters.json5)
(open a pull request) and you'll appear on the
[adopters page](../adopters.json5), alongside the
networks you can reach.

## Reference

- [Specification](../SPEC.md):
  normative behavior for everything above (§5 host API, §6 isolation, §12
  errors).
- [Adopters](../adopters.json5): the anonymizing
  networks and reference workers live today, with the specifier address for
  each and the chain it is published on.
- [`@0xbow/anon-rpc-rs-browser-harness`](../impl/browser-harness/):
  the harness package (README documents the full `WorkerInit`).
- Networks: see [the network integration guide](integrate-network.md) for the
  other side of this contract.
