# Integrate an anonymizing network

anon-rpc lets an anonymizing network (a mixnet, onion router, or RPC privacy
relay) offer its transport to every anon-rpc wallet at once, with no
per-wallet SDK integration. The network publishes its client as a *worker
bundle*, a single file identified by the `keccak256` hash of its bytes. A
specifier contract that the network owns publishes that hash onchain, and
wallets run the bundle in a sandbox that grants it a small capability API.
The sandbox limits a wallet's trust to the RPC path, and the hash pins that
trust to bytes anyone can audit.

The browser harnesses run bundles: in a web page, in a browser extension,
and in React Native on the web. The native packages run no bundles, as
[Worker isolation outside the browser](worker-isolation.md) explains.

This guide is for network developers. It covers three deliverables:

1. A conforming worker bundle: your network client, in one file.
2. A specifier contract that pins the bundle's hash and suggests where to
   fetch it.
3. Hosting for the bundle bytes, on any static host or over KPS.

## Author the worker

Start from a copy of
[`impl/passthrough-worker`](../impl/passthrough-worker/), a minimal
conforming worker. It carries a copy of the worker-facing types
(`spec-types.ts`), so your worker builds as a standalone file with no
dependency on any harness.

Every worker is an accept loop:

```ts
declare const anonRpcWorker: AnonRpcWorkerApi; // your entire platform

(async () => {
  // Set up your network client here (dial entry nodes through anonRpcWorker.kps,
  // read anonRpcWorker.config, load state from anonRpcWorker.storage…).

  anonRpcWorker.signalReady(); // or signalFailed({ code, message }) if you can't serve

  for (;;) {
    const call = await anonRpcWorker.acceptCall();
    if (call.kind !== "fetch") continue; // ignore call kinds you don't recognize
    call.respond(handle(call.url, call.requestInit));
  }
})();
```

The harness queues inbound calls in order, with backpressure, until the
worker accepts them, so calls that arrive during a slow startup wait in the
queue. A call leaves the queue only when the harness delivers it, when the
host cancels it, or when the worker dies and the harness fails the call back
to the host.

### Your platform: the capability API

The global `anonRpcWorker` holds everything your code gets (SPEC §7):

- **`kps`**: [KPS](https://ethereum.github.io/kps/) key-pinned streams.
  `dial("<ip>:<port>:<certhash>")` opens secure, multiplexed byte streams to
  a peer identified by a certificate hash. The harness bridges the
  transport, so the worker reaches peers without WebRTC or socket access.
  KPS is optional, and adopting it is a decision for your network: your
  nodes must run KPS listeners to be dialed this way. A worker can reach its
  network over WebSocket or any other ambient API, but it then works only on
  platforms that supply that API. The capability API, KPS included, is
  guaranteed on every harness platform. KPS connects to nodes directly by
  certificate hash and bypasses certificate authorities and domain
  registrars, which makes the network harder to censor.
- **`config`**: whatever the wallet passed at construction, delivered
  exactly as a plain value (JSON plus `undefined`, `Uint8Array`, and
  `ArrayBuffer`; SPEC §9.4). You define the schema; typical uses are entry
  node addresses, chain selection, and tuning. Document your schema for
  wallets.
- **`storage`**: an async binary key-value store, namespaced to your
  specifier address and persistent across restarts and page reloads, for
  data such as directory descriptors, cached circuits, and counters.
- **`log`**: console-like logging. The host collects entries with
  `acceptLog()` (SPEC §13.1), and a harness can echo uncollected entries to
  its console.
- **`signalReady()` / `signalFailed(reason?)`**: call `signalReady()` when
  you can serve. If you *can't* (bad config, entry nodes unreachable), call
  `signalFailed({ code: "your-code", message: "…" })`: the wallet's `ready`
  rejects with your `code` to branch on. Failure is final: after it, the
  harness delivers no more calls.

### Per-call options

Any key of the wallet's `fetch` init that the spec doesn't model also
arrives in `call.requestInit`, as a plain value (SPEC §9.1). The spec
defines one such key, `anonOptions.isolationKey` (§9.3): the wallet's
request that calls under different keys not be linkable to one another, as
if made by unrelated clients. Your worker decides whether and how to act on
it (separate circuits, routes, or connections). If it acts on the key, say
so in the docs you write for wallets.

### Conformance (SPEC §3.2)

- Respond to `fetch` calls through `acceptCall`, and serve Ethereum RPC
  either through general web request access or at a nominated URL such as
  `/ethereum-rpc`.
- Minimize ambient APIs. Anything you use beyond `anonRpcWorker`, `fetch`
  included, must exist on every platform a harness runs you on. Only the
  capability API is guaranteed.
- Don't depend on how the messaging under the capability API works; it's
  internal to each harness and varies.

### Build: your bytes are your identity

Bundle the worker into a single standalone file; the template uses esbuild
with IIFE output and no external imports. `workerHash()` pins the
exact bytes, so build deterministically, commit the toolchain, and publish
the source so anyone can rebuild the bundle and verify the hash. That
reproducibility is how your users audit the code they run.

Before publishing, test the bundle against the reference harness in one of
these ways:

- Drop the built bundle onto the
  [live demo](https://0xbow-io.github.io/anon-rpc-rs/demo/) to run it
  without a specifier.
- Point the demo at your specifier
  ([Publish the specifier](#publish-the-specifier)) on a local chain.
- Adapt the repository's end-to-end test, `impl/test/run-e2e.mjs`, which
  boots workers against mock specifiers.

## Publish the specifier

anon-rpc requires two view functions onchain (SPEC §4):

```solidity
interface IWorkerSpecifier {
  // keccak256 hash of the canonical worker bundle bytes.
  function workerHash() external view returns (bytes32);
  // Suggested locations from which the bundle MAY be retrieved.
  function workerResolvers() external view returns (string[] memory);
}
```

Any contract that exposes those two views is a specifier, so you can write
one that fits your network. Wallets pin the hash, and you design how it
changes: a multisig or timelock behind the setter, DAO-voted upgrades, or
onchain governance your network already has. Any update policy your users
trust can govern which code they run.

For a ready-made contract,
[`anon-rpc-specifier`](../crates/anon-rpc-specifier/)
deploys `WorkerSpecifier.sol`, which has a single owner:

- `setWorker(newHash, newResolvers)`: the owner publishes a version, and
  wallets load it on their next boot and verify it against the hash.
- `renounceOwnership()`: freezes the current hash permanently, so
  wallets trust these exact bytes in place of the owner.

Tell wallets which model you run.

`anon-rpc-specifier` is one Rust binary with no dependency on Node, Foundry,
or a Tor client. To install it and publish a bundle, run:

```sh
cargo install --locked \
  --git https://github.com/0xbow-io/anon-rpc-rs --tag v0.4.0-beta.4 anon-rpc-specifier
# RPC_URL and PRIVATE_KEY from the environment or ./.env
anon-rpc-specifier publish --bundle dist/worker.js \
  --resolver https://example.org/worker.js --github --chain-id 1 --verify sourcify
```

`publish` hashes the bundle and runs two checks before spending gas. Each
resolver must be an `http:` or `https:` URL that serves the pinned bytes,
and the balance must cover the estimated cost. The tool doesn't fetch
`kps:` resolvers, so a `kps:` entry fails the check: to list one, pass
`--skip-resolver-check` and check that resolver yourself. `publish`
then deploys, reads the contract back, and, with `--verify`, verifies the
source. Deployment costs about 1.1 million gas. `--github` also commits the
bundle to a content-addressed branch of your repository and adds its raw URL
as a resolver. `--dry-run` runs every check and sends nothing. After
deployment, `set-worker`, `transfer-ownership`, and
`renounce --irreversible` manage the specifier; with `--json`, each command
prints one JSON object.

## Host the bundle

Resolvers are advisory: a wallet accepts bytes that match the hash from any
source, so a host cannot change the code wallets run. List several
resolvers so that one host's outage doesn't block a wallet's boot:

- **Any static host.** Serve the exact bytes and mark them immutable with
  `Cache-Control: public, max-age=31536000, immutable`; the hash identifies
  the content, so changed bytes fail verification. The `--github` resolver
  from [Publish the specifier](#publish-the-specifier) is a static host with
  nothing for you to run.
- **Over KPS** (SPEC §4.1 and §4.2). A `kps:` resolver entry serves the
  bundle from your KPS endpoint, pinned by certificate hash, with no domain,
  certificate authority, or hosting provider involved. Each stream carries
  one `GET` in plain HTTP/1.1 syntax; §4.2 is self-contained and about a
  page long. The browser harnesses list in `Accept-Encoding` each of
  `zstd`, `br`, `gzip` and `deflate` that the browser's
  `DecompressionStream` decodes, and decode the one coding your response
  names in `Content-Encoding` before they check the hash, so you can serve
  the bundle compressed. KPS hosting is optional, but if
  your network already runs KPS endpoints, it makes wallet bootstrap as
  decentralized as the network. A reference responder over
  `@kpstreams/server` is about 40 lines; see the bundle server in
  `impl/test/run-e2e.mjs`.

Test a KPS server with Firefox as well as Chromium. The `listen` function of
`@kpstreams/server` 0.2.1 serves WebRTC through a single-port relay. The
relay reports its loopback socket to each client as the client's address, so
Firefox can't connect through it (Chromium can). The function also loads a
QUIC library that has Linux builds only. This repository's patched copy,
[`impl/third_party/kpstreams-server`](../impl/third_party/kpstreams-server/),
fixes both, as [`third_party/PATCHES.md`](../third_party/PATCHES.md)
describes, and the end-to-end test runs on it in both browsers. A wallet
whose `kps:` fetch fails falls through to your other resolvers, so list an
`https:` resolver beside a `kps:` one.

## Checklist

- [ ] Worker copies the template, serves Ethereum RPC through `acceptCall` (§3.2)
- [ ] `signalReady()` on success, `signalFailed({ code })` with documented codes on refusal
- [ ] `config` schema documented for wallets (if you need it)
- [ ] Deterministic single-file bundle; source published for hash verification
- [ ] Specifier deployed; its update governance (who can change the hash, or frozen permanently) stated publicly
- [ ] Two or more resolvers listed, serving byte-identical content
- [ ] Booted end-to-end on the live demo against your specifier
- [ ] Listed in [`adopters.json5`](https://github.com/0xbow-io/anon-rpc-rs/blob/main/adopters.json5) (open a pull request)

The `adopters.json5` file drives the demo's worker picker, the sample in the
wallet guide, and the [adopters directory](../adopters.json5), so a listing
is how wallet authors find you. Include an `exampleConfigNote` for anything
shared or provisional, such as a demo endpoint.

## Reference

- [Specification](../SPEC.md): §3.2 worker conformance, §4 identity, and §7
  to §13, the full capability API.
- [Wallet integration guide](integrate-wallet.md): what the other side sees.
