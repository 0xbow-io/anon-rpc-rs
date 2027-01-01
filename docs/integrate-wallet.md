# Integrate a wallet or app

anon-rpc makes your RPC requests anonymous by giving you an anonymized
`fetch` function.

The client code for an anonymizing network, the worker, runs inside a
sandbox. The sandbox reduces the risk to your users and makes it easier to
switch networks.

Your app sets up that sandbox and communicates with the worker inside it.
`@0xbow/anon-rpc-rs-browser-harness` is a library that does both inside your
app, and this guide shows how to use it. To build the sandbox yourself,
follow the [specification](../SPEC.md).

## Install

The package and the harness core it depends on are assets of this repository's GitHub releases. Download both into `vendor/`:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-browser-harness-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-harness-core-0.5.0-beta.1.tgz
```

In your `package.json` file, depend on the package's tar file. Then resolve its harness core dependency to its tar file with the override field your package manager reads: `overrides` for npm and Bun (shown in the following example), `pnpm.overrides` for pnpm, and `resolutions` for Yarn 4 (with `nodeLinker: node-modules` in `.yarnrc.yml`):

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-browser-harness": "file:./vendor/0xbow-anon-rpc-rs-browser-harness-0.5.0-beta.1.tgz"
  },
  "overrides": {
    "@0xbow/anon-rpc-rs-harness-core": "file:./vendor/0xbow-anon-rpc-rs-harness-core-0.5.0-beta.1.tgz"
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

// Optional: fetch calls made before readiness are buffered.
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

The sample's address is the passthrough worker, which fulfills calls with
an ordinary `fetch`. It exercises the sandbox and hash pinning without
anonymizing anything.
[adopters.json5](https://github.com/0xbow-io/anon-rpc-rs/blob/main/adopters.json5)
lists every known deployment and the config each one expects, and the
[live demo](https://0xbow-io.github.io/anon-rpc-rs/demo/) runs any of them.

<!--WORKER_PICKER:END-->

`worker.fetch` is this-bound: pass it as a free function to anything that
accepts a custom `fetch` or transport (a viem `custom` transport, an ethers
`FetchRequest` `getUrlFunc`, or a JSON-RPC wrapper you write).

## Per-call options

`anonOptions` carries options for the worker and is not part of the request
to the destination:

```ts
await worker.fetch(url, { method: "POST", body, anonOptions: { isolationKey: accountId } });
```

`isolationKey` asks that calls under different keys not be linkable to one
another, such as one key per account. Support varies by network, so check
what yours does with the key before you rely on it. Any other key of the
`init` argument of `fetch` also reaches the worker, as a plain value
(SPEC §9.1, §9.4). If a value isn't plain, the `fetch` call rejects with a
`TypeError`.

## What happens when you construct the worker

1. The harness calls `workerHash()` and `workerResolvers()` on the specifier
   contract through your bootstrap provider.
2. It fetches the worker bundle from the resolvers (`https:` URLs, or `kps:`
   entries served over KPS) and runs only bytes whose `keccak256` equals the
   pinned hash. Resolvers, CDNs, and mirrors are untrusted; the hash is the
   identity.
3. The bundle runs in a Web Worker inside a sandboxed null-origin iframe. Its
   entire platform is a small capability API: inbound `fetch` calls, the KPS
   transport, storage scoped to this specifier address, and logging. It has no
   ambient access to your page.

## Trust model

- **You are trusting the onchain hash**, that is, whoever controls the
  specifier contract. The code is auditable: anyone can rebuild the
  network's published bundle and check the hash.
- **Your bootstrap provider is trusted for one read.** The `workerHash()`
  value arrives through it, and a lying bootstrap RPC could point you at
  different code. Use the provider you already rely on. This one read is
  *not* anonymized (it happens before the worker exists); it
  reveals only that you're reading a specifier contract.
- **The worker sees all traffic routed through it.** The sandbox stops it
  from touching keys, cookies, or the DOM, and the pinned hash rules out
  silent substitution. But the worker holds the same position as any RPC
  endpoint. It sees every request, including signed transactions before
  broadcast, and produces the responses your application acts on, so a
  malicious worker can observe, censor, or lie. Choosing a network remains a
  trust decision: the sandbox limits what the worker can reach, and the hash
  makes the code you trust auditable.

## Errors and lifecycle

`worker.ready` rejects, and all pending and future `fetch` calls fail, when
the worker can't be started or has failed:

- No resolver yielded bytes matching the pinned hash.
- The worker crashed (uncaught errors are unrecoverable by design).
- The worker *declined*: a worker can call `signalFailed({ code, message })`
  (bad config, unreachable network, unsupported platform). The error that
  reaches you carries the network-defined `code`:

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

Individual `fetch` calls reject with `RpcError`, which carries the worker's
error `name`, `code` and details (SPEC §8). A call you cancel through `init.signal` rejects
with a standard `AbortError`, the same contract as the built-in `fetch`.

Practical notes:

- Keep one long-lived `AnonRpcWorker` per network and reuse it across
  requests.
- Calls made before `ready` resolves are buffered in order, so you can call
  `fetch` right after construction.
- `close()` fails anything in flight and releases the iframe and the worker.
  To reconnect, create another instance.
- The worker gets IndexedDB-backed storage namespaced to the specifier
  address (it persists across reloads); it can't read any other namespace.
- To collect the worker's log entries, call `worker.acceptLog()` in a loop.
  From the first call, the harness stops echoing them to the console.
- The harness reads a specifier on the chain it's published on, which can
  differ from the chain your calls go to. Nox, for example, is published on
  Sepolia and carries mainnet calls. When you set `specifierChainId` (or
  build the init with `knownWorkerInit`), the harness checks the
  `eth_chainId` of `rpcProvider` before reading the address, and fails with
  a `SpecifierChainError` on any other chain.
- A specifier's owner can change the code it pins. To run only the bundle
  you have reviewed, set `expectedWorkerHash` to its hash. The harness
  compares it with `workerHash()` before fetching anything, and when they
  differ it fails with a `WorkerHashMismatchError`.
- Workers of one specifier that boot at the same time through one
  `rpcProvider` object share the chain check and the specifier reads. A
  worker that boots later, such as the next worker of a `ReplacingWorker`,
  reads the specifier again and runs whatever it pins by then. The page fetches
  and verifies each bundle once per hash. A failed read is not kept.

## Networks and runtimes

A worker runs only in a runtime that provides what its bundle needs; the
harness doesn't adapt a bundle to a runtime. The published workers run as
follows:

| Worker | Anonymizes | Specifier chain | Config | Web page | Extension, Chromium | Extension, Firefox | Native packages |
| --- | --- | --- | --- | --- | --- | --- | --- |
| passthrough | No (reference) | mainnet | none | Runs | Runs | Runs | Does not run |
| Tor | Tor | mainnet | `gateways`, no default | Runs (Chromium, Firefox, Safari) | Runs | Runs | Does not run; `tor()` runs the same Tor client natively |
| Nym | Nym mixnet | mainnet | none | Runs (Chromium, Firefox) | Runs | Runs | Does not run; `nym()` runs a client written in this repository |
| Nox, a demo network | Sphinx mixnet over KPS | Sepolia | none | Runs (Chromium, Firefox) | Runs | Runs | Does not run; `nox()` runs a client written in this repository |

Nym runs with `config` left undefined. Your app must handle the following
behaviors, some specific to Nym and some shared by every worker:

- The first call to each host is slow. It resolves the name, then opens TCP
  and TLS across the mixnet, which took 16 to 35 s per host on Android
  Chrome. A warm route answers in about a second. Timeouts of 5 or 10 s
  canceled each of those first calls, so allow for route setup in your
  timeouts while Nym is selected.
- A worker keeps the gateway and exit it picks at boot, and it does not fail
  when that route stops carrying traffic. In 79 fresh boots on desktop
  Chromium and Android Chrome, 7 drew a route that failed every call.
  Another worker selects a route again, and `ReplacingWorker` starts one for
  you (see
  [Replace a worker whose route fails](../impl/browser-harness/README.md#replace-a-worker-whose-route-fails)
  in the browser harness README).
- Each worker is a separate client with separate memory, CPU, and route. On
  an Android Chrome emulator, each added 120 to 250 MB. Each Nym worker's
  cover traffic took about a quarter of the 4-vCPU device even when idle, so
  four workers left no headroom for first calls. `WorkerPool` keeps one
  worker per isolation group within a budget you set. For Nym on phones,
  start from a `maxWorkers` of half `navigator.hardwareConcurrency` (at
  least 1) and an `idleCloseMs` of 60 to 120 s (see
  [Run isolation groups under a worker budget](../impl/browser-harness/README.md#run-isolation-groups-under-a-worker-budget)).
- A worker that acts on an isolation key can keep identities apart inside
  itself. Pass `anonOptions.isolationKey` in the `init` argument of `fetch`
  (SPEC §9.3), one key per identity, such as an account or an operation with
  its receipt polls. The native `tor()` worker and the browser Tor
  worker read it: calls with different keys never share a circuit or a
  connection, so one Tor worker can carry every identity.
  A worker that does not define the key ignores it, so pass it only to a
  worker whose bundle hash you require.

Some RPC providers refuse requests that come over Tor, in the browser or in
a native package. Cloudflare, for example, can put a challenge page in front
of an endpoint for minutes at a time on every circuit. `fetch` then resolves
with status 403 and an HTML body, and the response has the header
`cf-mitigated: challenge`. Check for that header before you parse the body,
and send the call to another provider, because a new `isolationKey` gets the
same answer. Give each chain endpoints from at least two providers.

In a Firefox extension the worker lives in the event page, which Firefox
suspends 30 seconds after the extension's last event. The harness keeps the
page loaded while a worker boots and while a call waits for its response.
When Firefox suspends the page after that, it ends any response body still
streaming and any idle worker, and the worker boots again on next use. For
details, see [Firefox](../impl/browser-extension-harness/README.md#firefox)
in the extension harness README.

## Native platforms

The Rust crate [`anon-rpc`](../crates/anon-rpc/) sends requests over a
native Tor client with `AnonRpcWorker::tor`. Native packages run no worker
bundles, so they have no address or bundle constructor. Their
`AnonRpcWorker.tor()` runs the Tor client of `anon-rpc-tor-native`,
`AnonRpcWorker.nym()` and `AnonRpcWorker.nox()` run clients for
[Nym and Nox](../crates/anon-rpc/README.md#nym-and-nox), and
`AnonRpcWorker.direct()` sends calls without anonymity, for tests. Native apps get the same `AnonRpcWorker` from
packages over the crate:

- [Swift](../packages/swift/) for iOS and macOS, and
  [Kotlin](../packages/kotlin/) for Android.
- [React Native](../packages/react-native/), with the same API, name for
  name, on iOS and Android, and this harness on web.
- [Flutter](../packages/flutter/), with a `package:http` client in
  [`anon_rpc_rs_http`](../packages/flutter_http/).
- [Node](../packages/node/), with matching API names and streaming
  bodies.

Each package's README starts a worker with `tor()`.

## Try it

The [live demo](https://0xbow-io.github.io/anon-rpc-rs/demo/) is this
exact integration: paste a bootstrap RPC URL and a specifier address, and
watch an ETH balance stream through the sandboxed worker.

To list your wallet or app, add it to
[`adopters.json5`](https://github.com/0xbow-io/anon-rpc-rs/blob/main/adopters.json5)
in a pull request. It then appears on the
[adopters page](../adopters.json5), alongside the networks it can reach.

## Reference

- [Specification](../SPEC.md): normative behavior for everything in this
  guide (§5 host API, §6 isolation, §12 errors).
- [Adopters](../adopters.json5): the anonymizing networks and reference
  workers, with the specifier address for each and the chain it is
  published on.
- [`@0xbow/anon-rpc-rs-browser-harness`](../impl/browser-harness/): the
  harness package, whose README documents the full `WorkerInit`.
- [Network integration guide](integrate-network.md): the other side of this
  contract.
