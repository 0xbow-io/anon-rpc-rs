# Integrate an anonymizing network

anon-rpc lets an anonymizing network (a mixnet, onion router, or RPC privacy
relay) offer its transport to every anon-rpc wallet at once, with no
per-wallet SDK integrations. The mechanism: the network ships its client as a
**worker bundle**, a single file identified by the `keccak256` hash of its
bytes; that hash is published onchain in a specifier contract the network
owns; and wallets run the bundle in a sandbox, granting it a small capability
API. The trust a wallet extends is narrow, bounded to the RPC path by the
sandbox, and pinned to bytes anyone can audit.

This guide walks through providing that: authoring a conforming worker,
publishing its specifier, and hosting the bytes. Three deliverables:

1. a conforming **worker bundle** (your network client, one file);
2. a **specifier contract** pinning its hash and suggesting where to fetch it;
3. hosting for the bundle bytes (any static host; or over KPS itself).

## 1. Author the worker

Start by copying [`impl/passthrough-worker`](../impl/passthrough-worker/),
a complete, minimal, conforming worker. It deliberately **copies** the
worker-facing types (`spec-types.ts`) rather than importing them: your worker
is a standalone artifact, buildable with no dependency on any harness.

The shape of every worker is an accept loop:

```ts
declare const anonRpcWorker: AnonRpcWorkerApi; // your entire platform

(async () => {
  // Set up your network client here (dial entry nodes via anonRpcWorker.kps,
  // read anonRpcWorker.config, load state from anonRpcWorker.storage…).

  anonRpcWorker.signalReady(); // or signalFailed({ code, message }); see below

  for (;;) {
    const call = await anonRpcWorker.acceptCall();
    if (call.kind !== "fetch") continue; // future call kinds: ignore unknown
    call.respond(handle(call.url, call.requestInit));
  }
})();
```

The harness queues inbound calls in order, with backpressure, buffering them
until the worker accepts, so a slow startup loses nothing. A call leaves the
queue only by being delivered, aborted by the host, or failed back to the
host if the worker dies; none are silently discarded.

### Your platform: the capability API

Everything your code gets is on the global `anonRpcWorker` (SPEC §7):

- **`kps`**: [KPS](https://ethereum.github.io/kps/) key-pinned
  streams: `dial("<ip>:<port>:<certhash>")` opens secure, multiplexed byte
  streams to a peer identified by a certificate hash. The worker-side API is
  ready-made (the harness bridges the transport, no WebRTC or socket access
  required), but *using* it is a real adoption decision on the network side:
  your nodes must run KPS listeners to be dialed this way. It's optional; a
  worker can instead reach its network over WebSocket or any other ambient
  API, at a portability cost, because a worker that relies on APIs outside
  the capability set only works on platforms that supply them, while the
  capability API (KPS included) is guaranteed on every harness platform.
  What KPS buys is direct connections to nodes without the blessing of
  certificate authorities or domain registrars: a substantial gain in
  censorship resistance.
- **`config`**: whatever the wallet passed at construction, delivered
  exactly as a plain value (JSON plus `undefined`, `Uint8Array` and
  `ArrayBuffer`; SPEC §9.4), schema entirely yours. Typical use: entry node addresses, chain
  selection, tuning. **Document your schema for wallets.**
- **`storage`**: async binary key-value store, namespaced to your specifier address,
  persistent across restarts and page reloads. Directory descriptors, cached
  circuits, counters.
- **`log`**: console-like. The host collects entries with `acceptLog()`
  (SPEC §13.1), and a harness may echo uncollected entries to its console.
- **`signalReady()` / `signalFailed(reason?)`**: call `signalReady()` once
  you can serve. If you *can't* (bad config, entry nodes unreachable),
  call `signalFailed({ code: "your-code", message: "…" })` instead of hanging:
  the wallet's `ready` rejects with your `code` to branch on. Failure is
  final: after it, the harness delivers no more calls.

### Per-call options

`call.requestInit` carries more than the request. Any key of the wallet's
`fetch` init that the spec doesn't model arrives there too, as a plain value
(SPEC §9.1). The spec defines one, `anonOptions.isolationKey`: the wallet's
intent that calls made under different keys not be linkable to one another,
as if made by unrelated clients. Whether and how your worker acts on it
(separate circuits, routes, connections) is up to you; if it does, say so in
the docs you write for wallets.

### Conformance (SPEC §3.2)

- Respond to `fetch` calls with `acceptCall`; enable Ethereum RPC either as
  general web request access or at a nominated URL like `/ethereum-rpc`.
- **Minimize ambient APIs.** Anything you use beyond `anonRpcWorker` (even
  `fetch`) must exist on every platform a harness runs you on. The capability
  API is guaranteed; the rest is not.
- Don't depend on how the messaging under the capability API works; it's
  harness-internal and varies.

### Build: your bytes are your identity

Bundle to a **single standalone file** (the template uses esbuild, IIFE,
no external imports). The exact bytes are what `workerHash()` pins, so build
deterministically, commit the toolchain, and publish the source so anyone can
rebuild and verify the hash. That reproducibility is your users' audit trail.

Test against the reference harness before publishing. Drop the built bundle
onto the [live demo](https://0xbow-io.github.io/anon-rpc-rs/demo/) to run it
without a specifier, point the demo at your specifier (next step) on a local
chain, or adapt the repository's end-to-end test (`impl/test/run-e2e.mjs`),
which boots workers against mock specifiers.

## 2. Publish the specifier

The onchain surface anon-rpc requires is deliberately tiny (SPEC §4):

```solidity
interface IWorkerSpecifier {
  // keccak256 hash of the canonical worker bundle bytes.
  function workerHash() external view returns (bytes32);
  // Suggested locations from which the bundle MAY be retrieved.
  function workerResolvers() external view returns (string[] memory);
}
```

Any contract exposing those two views is a specifier, and implementing your
own is squarely in your wheelhouse. The hash is what wallets pin; **how it
changes is your governance design space**: a multisig or timelock behind the
setter, DAO-voted upgrades, integration with onchain machinery your network
already has. Whatever update policy your users already trust in you can
govern which code they run.

For a ready-made starting point,
[`anon-rpc-specifier`](../crates/anon-rpc-specifier/)
deploys `WorkerSpecifier.sol`, a deliberately simple single-owner model:

- `setWorker(newHash, newResolvers)`: the owner ships a new version; wallets
  pick it up on their next boot, keccak-verified as ever;
- `renounceOwnership()`: freeze the current hash **forever**, converting
  "trust the owner" into "trust these exact bytes". Say which model you run.

`anon-rpc-specifier` is one Rust binary that doesn't need Node, Foundry, or
a Tor client:

```sh
cargo install --locked --git https://github.com/0xbow-io/anon-rpc-rs anon-rpc-specifier
# RPC_URL and PRIVATE_KEY from the environment or ./.env
anon-rpc-specifier publish --bundle dist/worker.js \
  --resolver https://example.org/worker.js --github --chain-id 1 --verify sourcify
```

`publish` hashes the bundle, checks that each resolver (`http:` and `https:` URLs and
`kps:` resolver strings) serves the pinned bytes *before* spending gas, checks
that the balance covers the estimated cost, deploys, reads the contract back,
and verifies the source. Deployment costs about 1.1M gas. `--github` also publishes
the bundle to a content-addressed branch of your repository and adds its raw URL as
a resolver; `--dry-run` runs every check and sends nothing. `set-worker`,
`transfer-ownership`, and `renounce --irreversible` manage the specifier
afterward; with `--json`, each prints one JSON object.

## 3. Host the bundle

Resolvers are advisory (any bytes matching the hash are accepted, from
anywhere), so hosting is low-stakes and you should list several:

- **Any static host.** Serve the exact bytes; mark them immutable
  (`Cache-Control: public, max-age=31536000, immutable`; the content is
  hash-addressed, so changed bytes would only fail verification). The
  `--github` resolver above is a zero-infrastructure version of this.
- **Over KPS itself** (SPEC §4.1–4.2), the no-CA ideal: a `kps:` resolver
  entry serves the bundle from your own KPS endpoint, pinned by certificate
  hash, with no domain, certificate authority, or hosting provider anywhere
  in the chain. It's one `GET` per stream in plain HTTP/1.1 syntax (§4.2 is
  self-contained, about a page; harnesses advertise `Accept-Encoding` and
  decode the codings they advertise, such as gzip and deflate). Optional, but if your network already runs KPS
  endpoints, it makes wallet bootstrap exactly as decentralized as the
  network itself. A reference responder over `@kpstreams/server` is about 40
  lines; see the bundle server in `impl/test/run-e2e.mjs`. Check your KPS
  server with Firefox as well as Chromium. `@kpstreams/server` 0.2.1's
  `listen` serves WebRTC through a single-port relay that reports its own
  loopback socket to each client as the client's address, so Firefox cannot
  connect through it (Chromium can), and it loads a QUIC library with Linux
  builds only. This repository's patched copy,
  [`impl/third_party/kpstreams-server`](../impl/third_party/kpstreams-server/),
  fixes both, as [`third_party/PATCHES.md`](../third_party/PATCHES.md)
  describes; the end-to-end test runs on it in both browsers. A wallet whose
  `kps:` fetch fails falls through to your other resolvers, so list an
  `https:` resolver beside a `kps:` one.

## Checklist

- [ ] Worker copies the template, serves Ethereum RPC through `acceptCall` (§3.2)
- [ ] `signalReady()` on success, `signalFailed({ code })` with documented codes on refusal
- [ ] `config` schema documented for wallets (if you need it)
- [ ] Deterministic single-file bundle; source published for hash verification
- [ ] Specifier deployed; its update governance (who can change the hash, or frozen forever) stated publicly
- [ ] Two or more resolvers listed, serving byte-identical content
- [ ] Booted end-to-end on the live demo against your specifier
- [ ] Listed in [`adopters.json5`](https://github.com/0xbow-io/anon-rpc-rs/blob/main/adopters.json5) (open a pull request)

That file drives the demo's worker picker, the sample in the wallet guide, and
the [adopters directory](../adopters.json5), so a listing is how wallet
authors find you. Include an `exampleConfigNote` for anything shared or
provisional, like a demo endpoint.

## Reference

- [Specification](../SPEC.md): §3.2
  worker conformance, §4 identity, §7–§13 the capability API in full.
- [Wallet integration guide](integrate-wallet.md): what the other side sees.
