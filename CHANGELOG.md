# Specification changelog

Changes to [SPEC.md](SPEC.md) by specification version.

## Unreleased

- §5.2: `WorkerPool.group()` takes a `callTimeoutMs`, which replaces the pool's for that group. One deadline had to fit both a short call and a large download.
- §9.2: a native lane, and a worker that builds its own HTTP request, send `Accept-Encoding: gzip` when the call sets neither `Accept-Encoding` nor `Range`, and deliver a gzip body decoded, without `Content-Encoding` and `Content-Length`, as a browser's `fetch` does. A body of several members decodes as one. A truncated or corrupt body fails with `protocol-error`, and one that decodes past 1 MiB and 128 times its encoded bytes with `too-large`. JSON pages came uncompressed, and gzip makes one about 6.6 times smaller.
- §9.3: an exit failure also covers a circuit that failed on the way to the exit, such as `CircuitCollapse`, as the harnesses already treat it. It also covers a stream lost before any of the request was sent, such as during the TLS handshake.
- §13.1: a harness may redact an entry's arguments, which §14 already said that §13 permits.
- Not breaking for a host that reads bodies as `fetch` delivers them. A host that set no `Accept-Encoding` and read `Content-Length` no longer gets it on a decoded response.

## 0.4.0 (2026-12-19)

- §5.1: a worker started in place of a retired one reads the specifier again. A harness can share a read among workers that start while it is in flight, but not hand a later worker a read that had already settled. The browser harness kept each provider's read until the page reloaded. After `setWorker`, a replacing worker restarted on the bundle the specifier had pinned before.
- Not breaking. A host that starts workers one after another through one provider makes the two §4 reads for each.

## 0.4.0 (2026-11-02)

Bounds a replacing worker's calls to the end of the response body, stops starts after a refused bundle hash, leaves a live worker that takes keys in place, and gives every call one empty User-Agent.

- §5.1: `callTimeoutMs` runs to the end of the response body. A body still open then errors with `timeout`, and route health counts nothing more for the call. It bounded the wait for the response head only, so a body that stopped held the call. `AnonRpcWorker` keeps no call deadline.
- §5.1, §5.2: a start or `ready` that fails because the specifier pins a bundle other than `expectedWorkerHash` starts no other worker, and every call fails with that error until `close()`; in a pool, every later `group()`, start and spare refill fails with it, and a group whose worker is already running or starting keeps it. Restarting read the specifier again for a bundle the host had refused.
- §5.1: route health counts only calls without an `isolationKey`, over the worker's one route. A call under a key counts for nothing, and a worker that has failed is retired at the call it fails, with or without a key. A worker that takes keys is a whole client that builds its routes again: in matched gateway outages, retiring it recovered no sooner and closed the calls in flight. The exit failure definition moves to §9.3, where a host uses it.
- §9.1: every fetch call carries exactly one `user-agent` header, its value empty, after the host's other headers, in place of any the host set. A User-Agent names the software making the call, which a destination could use to link calls.
- Breaking for hosts that read a response body past `callTimeoutMs`, that expect a restart after a hash refusal, that rely on a failing key retiring a worker, or that send their own User-Agent.

## 0.4.0 (2026-10-30)

Adopts the per-call options of upstream anon-rpc 0.4.0, which replace the worker-defined fields of 0.3.5.

- §5, §9.1: entries of the host's fetch `init` that §9.1 does not model are forwarded to the worker in `requestInit`, so workers can accept per-call options. Standard fetch fields §9.1 does not model, such as `cache`, are forwarded too. Values must be plain values (§9.4), or the host's `fetch` rejects with `TypeError`, because a dropped option fails silently. `fetch` is typed `AnonFetch`, which accepts these entries and remains assignable to `typeof fetch`. A host API without `init` takes them as a map and fails a call whose map is not plain with `unsupported`. Replacing workers and pool groups pass them on, and a harness never logs their values.
- §9.3: `anonOptions`, a namespace of per-call options defined only by this specification, forwarded as a whole so older harnesses carry options defined later. First option: `isolationKey`, the host's intent that calls under different keys not be linkable to one another, as if made by unrelated clients. How a worker acts on it is up to the worker.
- §9.4: plain values: JSON values plus `undefined`, `Uint8Array` and `ArrayBuffer`, with copying rules precise enough that a `postMessage` harness and an interpreter-based one (QuickJS) deliver the same thing. Numbers cross exactly, `NaN`, `±Infinity` and `-0` included. Cyclic values are rejected with `TypeError`.
- §5, §7.1: `WorkerInit.config` is a plain value rather than any structured-cloneable value, so every harness can deliver it identically; the constructor throws `TypeError` otherwise. The plain-value rule narrows what a host may pass: `Date`, `Map`, class instances and the like are no longer accepted.
- §5.1: a call whose forwarded entries (§9.1, §9.4) or `anonOptions` (§9.3) the harness rejects counts for nothing toward route health, so a malformed call leaves a working worker in place.
- §8: a failed call's error carries its other plain-valued properties to the host as details, beside `name`, `code` and `message`. tor-js 0.4.4 sets `torKind`, Arti's kind for the failure, so a host can tell an exit that failed to open a stream, where a new `isolationKey` gets a new circuit, from a destination that refused it. The harness dropped every property but `code`.
- §5.1: an exit failure, a failed call whose `torKind` detail (§8) says the circuit's exit did not open the stream, counts for nothing toward route health under an `isolationKey`, and as a failed call without one. The exit failed, not the route, and the host moves the key for a new circuit, as Tor moves a stream whose exit failed. A worker that had not answered was retired at its first exit failure, so a host's call under a new key waited for a new worker. §5.1 no longer says a worker keeps the route it picks when it starts.
- §5.1: route health is judged per route, a call's `anonOptions.isolationKey` or the one route of calls without a key. A worker that isolates by key keeps a circuit per key, and one key's circuit can stop carrying calls while the others answer; counted per worker, their answers kept such a worker in place.
- Breaking for hosts that pass non-plain config, for hosts that relied on a non-plain `init` member being dropped, and for workers that read 0.3.5's top-level `isolationKey`, which is now `anonOptions.isolationKey`. Harness implementers: request normalization must forward and validate these entries.

## 0.3.5 (2026-10-22)

- §9.3: worker-defined fields. A host may pass `init` members this document does not define, and the harness delivers them to the worker as members of `requestInit`. It delivers every own member that is not a Fetch standard `RequestInit` member and whose value is a worker value (JSON or `Uint8Array`), and never logs them. Any other value stays behind, and the call is still sent. A host API without `init` takes them as a map beside the request. Harnesses dropped these members, so a worker-specific option such as an isolation key could not reach the worker; sent as a header instead, it reaches the destination whenever a worker does not know the header. Additive: a host that passes no such members, and a worker that defines none, are unaffected.

## 0.3.4 (2026-10-21)

- §5.1, §5.2: `ReplacingWorker` and `WorkerPool`, an optional host-side API. A worker keeps the route it picks when it starts, and a route can carry nothing while the worker never fails, so a host needs a new worker to recover. `ReplacingWorker` replaces one by a stated route-health rule. `WorkerPool` runs one per isolation group under a budget of live workers, with spares and idle close; at the cap, groups wait first come first served while the least recently used groups give up their workers. The harnesses offered both outside this document; specifying them holds the JavaScript and native implementations to one behavior. Additive: a harness need not offer them.

## 0.3.3 (2026-10-21)

- §5: `WorkerInit.expectedWorkerHash`: a host can require the bundle hash it has reviewed. The harness compares it with the specifier's `workerHash()` before obtaining any bundle and fails `ready` when they differ. A change to the code a specifier pins then reaches only hosts that have accepted it. Hosts did this by intercepting the `workerHash()` read in their bootstrap provider; the field makes it part of the harness and of every native package. Additive: a host that does not set it is unaffected.

## 0.3.2 (2026-09-25)

- §4.1: `blob:` URLs are a recognized resolver kind, as browsers define the scheme (and as an equivalent platform defines its own). Such an entry denotes bytes held by one running program, so it cannot appear usefully in a deployed contract. It exists for a host that builds a specifier locally around bytes it already has, such as a developer running an unpublished worker. Verification is untouched: the pinned hash is still the identity and the bytes are still checked against it. Additive.
- §5, §13.1: `acceptLog()`: a host can collect the worker's §13 log calls instead of leaving them wherever the harness happened to put them. The host pulls one entry per call, mirroring the worker's `acceptCall()`, so ordering and back-pressure come from the same shape rather than from a callback the harness drives. Entries are retained up to a harness-chosen bound and MAY be dropped beyond it (the one place a harness may lose a log call it already accepted). Entries retained when a worker fails stay deliverable, because the last entries a worker logs usually explain why it failed. Additive for hosts: one that never calls it is unaffected, and where a harness routes uncollected entries is left unspecified. Harness implementers: `AnonRpcWorker` gains a required method.

## 0.3.1 (2026-09-16)

- §5, §6: `WorkerInit.iframeUrl`: a host can tell a browser harness where to load the null-origin document from, instead of the harness constructing one inline. A `srcdoc` frame inherits the embedder's Content Security Policy, and a document can tighten that policy from within but cannot relax it. An embedder whose policy omits `'unsafe-inline'` (an MV3 browser extension, or any site with a strict `script-src`) therefore could not run the inline bootstrap at all. §6 requires the `sandbox` attribute regardless, requires same-origin, and states that the field grants the worker nothing. Additive: harnesses that do not use an iframe ignore it, and hosts that do not set it are unaffected.

## 0.3.0 (2026-07-27)

- §5, §7: `signalFailed(reason?)`: a worker can report that it cannot become ready (or has unrecoverably failed). `ready` rejection semantics are specified (integrity failure, uncaught worker error, `signalFailed`), and a failed worker fails all pending and future calls. Breaking for harness implementers: `AnonRpcWorkerApi` gains a required method.

## 0.2.1 (2026-07-27)

- §4.2: content codings over kps resolvers: the request advertises what the harness's environment can decode (`Accept-Encoding`), a response may use exactly one advertised coding (`Content-Encoding`), and the body-size cap applies to the decoded bytes. The hash check always runs over the decoded bytes.

## 0.2.0 (2026-07-24)

- §4.1, §4.2: `workerResolvers()` entries specified: `https:` URLs and kps resolver strings, with a self-contained GET-over-KPS exchange for the latter; unrecognized entries are ignored.
- §5, §7.1: hosts can pass `WorkerInit.config`, delivered to the worker as `anonRpcWorker.config`: structured-cloneable, opaque to the harness, fixed for the worker's lifetime.
- §10: tracks the KPS specification at version `^0.2.1`, which adds flow control to the WebRTC framing via a breaking wire change (0.1.x and 0.2.x peers do not interoperate). API surface: `KpsConn.remoteAddress` added; bracketed IPv6 address form documented.
- Non-normative design rationale moved from `draft-worker-api.md` (now removed) into Appendix A.

## 0.1.0 (2026-06-24)

- Initial draft.
