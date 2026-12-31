# anon-rpc Specification

- **Status:** Draft
- **Version:** 0.4.0
- **Date:** 2026-12-19

This document is the normative specification for **anon-rpc**, a standard that lets a wallet or application make anonymized RPC requests by running hash-pinned client code inside a sandboxed worker, and granting that code a small, explicit, transport-neutral capability API.

Appendix A gives non-normative design rationale.

## 1. Introduction and scope

A wallet that wants to read from or write to a chain must reach an RPC endpoint. Doing so through a fixed gateway concentrates observation: the gateway learns who asks for what. anon-rpc lets the wallet instead run a pluggable **anon-client** that routes requests through an anonymity network, while keeping that client code from touching wallet secrets, cookies, or the DOM.

This specification covers the full system:

- how anon-client worker code is identified, located, and integrity-checked (§4);
- how a host bootstraps and integrates an anon-client, and optionally replaces and pools workers (§5);
- the isolation properties a worker runs under (§6);
- the **worker capability API** the worker is granted: inbound calls, KPS transport, storage, and logging (§7 to §13);
- the error model (§12) and security considerations (§14).

The KPS wire protocol itself is out of scope and is defined by the KPS project (see §15). This document specifies only the worker-facing KPS API and the harness obligations behind it.

## 2. Terminology

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in all capitals.

- **Worker**: the anon-client program, distributed as a bundle of bytes, that performs anonymized requests. It is the conformance target of §3.2.
- **Harness**: the runtime that loads a worker, enforces its isolation, and implements the capability API the worker is granted. It is the conformance target of §3.1. A *browser harness* runs the worker in a Web Worker inside a null-origin iframe.
- **Host**: the wallet or application that integrates a harness and consumes the anonymized `fetch` it produces.
- **Specifier Contract**: an onchain definition (an `IWorkerSpecifier`, §4) that specifies a worker bundle by hash and where to obtain it.
- **Capability API**: the object exposed to worker code as its entire platform interface (`AnonRpcWorkerApi`, §7).
- **KPS**: Key Pinned Streams: secure multiplexed byte streams to a peer identified by a certificate hash rather than a CA-signed domain (§10).
- **Call**: a request made by the host *into* the worker (for example, a `fetch` call), as opposed to a capability the worker invokes.

## 3. Conformance classes

### 3.1 Conforming harness

A conforming harness MUST:

- verify worker-bundle integrity before execution as specified in §4;
- implement `AnonRpcWorker` for the host (using the same name) (§5);
- enforce the worker isolation properties of §6;
- implement `AnonRpcWorkerApi` for the worker under the name `anonRpcWorker` (§7);
- implement the semantics of every capability it exposes as specified in §7 to §11.

### 3.2 Conforming worker

A conforming worker MUST:

- use `anonRpcWorker.acceptCall` to respond to calls of type `fetch`;
- enable Ethereum RPC in at least one of the following ways:
  - provide general web request access, or
  - serve Ethereum RPC at a nominated URL such as `/ethereum-rpc`.

The worker SHOULD minimize its usage of ambient APIs other than the capability API (§7). A worker that uses other APIs doesn't run on platforms that don't provide them.

A conforming worker MUST NOT depend on the messaging protocol used to implement the capability API.

### 3.3 Secondary roles

A **Specifier Contract** MUST conform to §4.

## 4. Worker identity and integrity

> [!NOTE]
> The contents of §4 and §5 are derived from the anon-rpc proposal article (§15).

A worker bundle MUST be identified by content hash, not by location. A specifier contract is an onchain object exposing at least:

```solidity
interface IWorkerSpecifier {
  // keccak256 hash of the canonical worker bundle bytes.
  function workerHash() external view returns (bytes32);
  // Suggested locations from which the bundle MAY be retrieved.
  function workerResolvers() external view returns (string[] memory);
}
```

A harness MAY obtain the bundle bytes by any means. Any bytes matching the hash are equally acceptable regardless of source; `workerResolvers()` is advisory only.

If the bundle hash does not equal `workerHash()`, the harness MUST reject it.

### 4.1 Resolver entries

Each `workerResolvers()` entry is one of:

- an `https:` URL, fetched with a plain HTTP GET;
- a **kps resolver string**, fetched over KPS (§4.2);
- a `blob:` URL, as browsers define it (and, on a platform providing the same thing, as that platform defines it), fetched from the host's own environment.

A harness MUST ignore entries it does not recognize.

A `blob:` entry denotes bytes already held by one running program, so it cannot appear usefully in a deployed specifier contract. It is for a host that constructs a specifier locally around bytes it already has, such as a developer running a worker that has not been published. It changes nothing else: the pinned hash is still the identity, and the bytes are still verified against it before they run.

The kps resolver grammar:

```text
kps-resolver = "kps:" kps-addr path
kps-addr     = <a KPS Address, verbatim (§10)>
path         = "/" path-absolute        ; per RFC 3986
```

Example:

```text
kps:198.51.100.7:12298:uEiAxk...9Qw/keccak/19/4f04bde4925f6bbb0bd8bdfceca7251125eaa0664ce3c0c25dce2a1545338d
```

- A kps resolver is deliberately not a URL and MUST NOT be fed to generic URL parsers (the address form is not a valid URL authority). The scheme has no `//` after it, to signal that the string is not a URL.
- Parse by removing the `kps:` prefix and splitting at the first `/`: the left part is passed verbatim to the KPS dial operation; the right part (including the leading `/`) is the request target. This is unambiguous because a certhash is multibase-`u` base64url (alphabet `A–Z a–z 0–9 - _`) and never contains `/`, and bracketed IPv6 hosts never contain `/`.

### 4.2 Fetching a bundle over KPS

To fetch from a kps resolver, a harness dials the address (browser harnesses over WebRTC, native over QUIC, per §10) and performs **one request/response exchange on one KPS stream**, in HTTP/1.1 syntax. The syntax is deliberately plain HTTP so that ordinary HTTP software behind a byte-stream bridge can serve bundles; the profile below is strict, and a recipient observing a violation MUST abandon the exchange rather than recover leniently.

Request (the harness writes, then calls `closeWrite()`):

```http
GET <path> HTTP/1.1
Host: <certhash of the dialed address>

```

- Header fields are one per line, CRLF-terminated, followed by an empty line; a `GET` request has no body.
- `Host` is REQUIRED (HTTP/1.1 requires it and strict stacks reject its absence); its value SHOULD be the certhash of the dialed address, verbatim. Servers MUST NOT treat `Host` as a trust input; trust comes from the KPS handshake.
- The request SHOULD include `Accept-Encoding` listing the content codings the harness can decode with facilities ambient in its environment (for example, `gzip, deflate` where a decompression stream is available); the header is omitted when there are none. A harness MUST NOT advertise a coding it cannot decode.

Response (the harness reads a status line, header fields, an empty line, then body bytes until EOF):

- The body is delimited by EOF (the server's `closeWrite()`), not by framing. `Content-Length`, when present, is advisory (for example, for progress reporting).
- Any status other than `200` fails that resolver. Redirects (3xx) MUST NOT be followed; alternative locations are expressed as additional resolver entries.
- `Transfer-Encoding` in either direction is forbidden; a message carrying it MUST abandon the exchange. (With EOF-delimited bodies, no chunked encoding, and one exchange per stream, the HTTP/1.1 request-smuggling/desync bug class structurally cannot occur.)
- The response MAY carry `Content-Encoding` with exactly one coding the request advertised; the harness MUST then decode the body before the hash check. `identity`, or no `Content-Encoding`, means the body is the bundle bytes as-is. Anything else (a coding the request did not advertise, or a list of codings) fails that resolver.
- A harness SHOULD cap the accepted body size. With a content coding the cap MUST be enforced on the decoded bytes (a small compressed body must not expand past the cap), and SHOULD also be enforced on the wire bytes.

The stream carries exactly one exchange: after the response body, both sides close. Connection reuse happens at the KPS layer: one connection, many streams.

Integrity never depends on the transport: whether bytes came from `https:` or `kps:`, and whatever content coding carried them, only `keccak256(bytes) == workerHash()` over the decoded bytes admits them (§4).

## 5. Host-side harness API

The harness code MUST implement `AnonRpcWorker` for the host:

```ts
export class AnonRpcWorker {
  constructor(init: WorkerInit);

  // Resolves when the worker is loaded and has called its signalReady() method.
  // Rejects when the worker cannot be started or has failed (see below).
  ready: Promise<void>;

  // Implements the web fetch API, with the init extensions of §9.1. This
  // field MUST be this-bound; it MUST work normally when used as a free
  // function. This means a function accepting fetch as a parameter can accept
  // it as `useFetch(worker.fetch)` and not require
  // `useFetch(worker.fetch.bind(worker))`.
  fetch: AnonFetch;

  // Resolves with the next log entry the worker has produced (§13), waiting
  // for one if none is retained. The host pulls; the harness never pushes.
  // An abort withdraws the caller without consuming an entry.
  acceptLog(opts?: { signal?: AbortSignal }): Promise<LogEntry>;

  // Clean up resources. For a web harness this means the iframe and its web worker
  // are removed.
  close(): void;
}

export type LogEntry = {
  level: "debug" | "info" | "warn" | "error";
  args: LogArg[];
};

export type WorkerInit = {
  // The contract specifier address
  address: string;

  // Delivered to the worker as `anonRpcWorker.config` (§7.1). Opaque to the
  // harness; its meaning is defined by the worker.
  config?: PlainValue;

  // Where a browser harness loads its null-origin document from, for an
  // embedder whose Content Security Policy does not let the harness construct
  // one inline (§6). A harness that does not use an iframe MUST ignore it.
  iframeUrl?: string;

  // The bundle hash the host requires: "0x" and 64 hex digits, compared
  // without regard to case. See below.
  expectedWorkerHash?: string;

  preExisting?: {
    // An Ethereum RPC provider used to break the circular dependency: we need
    // to read the chain to instantiate our anonymous system for reading
    // the chain.
    rpcProvider?: RpcProvider;
  };
};
```

`WorkerInit.expectedWorkerHash` lets a host accept only the code it has reviewed. When it is present, the harness MUST compare it with the specifier's `workerHash()` (§4) after reading the specifier and before obtaining any bundle, and MUST NOT obtain a bundle when they differ. A value that is not `0x` followed by 64 hex digits MUST be refused before the specifier is read: at construction by a harness that refuses a malformed `WorkerInit` there, and otherwise by failing `ready`. When it is absent, the harness runs whatever bundle the specifier pins.

`ready` MUST reject when the worker cannot be started or has failed:

- `expectedWorkerHash` differs from the specifier's `workerHash()`;
- no bundle with the pinned hash could be obtained (§4 to §4.2);
- the worker suffered an uncaught error: untrusted code in an unknown state MUST be treated as an unrecoverable failure;
- the worker reported failure through `signalFailed()` (§7).

After such a failure the harness MUST also fail all pending and future `fetch` calls, so that no call waits on a worker that cannot serve.

### 5.1 Replacing a worker

A worker's route can carry nothing while the worker never fails, so `ready` resolves and every call then fails or never settles; and a worker that has failed stays failed. Either way the only recovery is a new worker. A harness MAY offer `ReplacingWorker`, a `fetch` over a worker that it starts on first use and replaces when the worker's route stops carrying calls. A harness that offers it MUST implement it as this section specifies.

```ts
export class ReplacingWorker {
  constructor(options: {
    // Starts a worker. `signal` aborts when that worker is closed.
    start: (signal: AbortSignal) => AnonRpcWorker | Promise<AnonRpcWorker>;
    // How long a call may take once the worker is ready, to the end of its
    // response body. AnonRpcWorker (§5) has no call deadline.
    callTimeoutMs?: number;
    // How long `start` and the worker's `ready` together may take.
    readyTimeoutMs?: number;
  });

  // Implements the web fetch API, this-bound as AnonRpcWorker.fetch is.
  fetch: typeof fetch;

  // Starts a worker if none is in use, without a call, and settles when it is
  // ready; it rejects as a call waiting for that worker would.
  ready(): Promise<void>;

  // Closes the worker in use. Pending and later calls fail with `closed`.
  close(): void;
}
```

A harness whose host API cannot take a function, such as a C ABI, MAY take `start` as a description of the worker instead, in the form its worker constructors take. Each worker is then constructed from that description. A worker started from a specifier reads it again, through the same host-served provider.

- **Starting.** The first `fetch` or `ready()`, and the first after the worker in use was retired, starts a worker, which concurrent calls share. If `start` fails, the worker's `ready` rejects, or the two together take longer than `readyTimeoutMs`, the harness MUST retire the worker and fail the calls waiting for it with that error (code `timeout` for the deadline). Each worker started reads the specifier again (§4), so a change to what it pins reaches the next worker. A harness MAY share one read among workers that start while that read is in flight, but MUST NOT give a worker a read that settled before the worker started. The next call starts another worker, except after a hash refusal: when `start` fails, or `ready` rejects, because the specifier pins a bundle other than `expectedWorkerHash` (§5), the harness MUST NOT start another worker. That call, every call waiting for the worker, and every later `fetch` and `ready()` MUST fail with that same error, and the harness MUST NOT read the specifier again, until `close()`, after which they fail with `closed`. The pinned bundle stays the same until the specifier changes, so another start would only read the specifier and refuse again.
- **Call deadline.** `callTimeoutMs` runs from when the worker is ready to the end of the response body; waiting for a worker does not count. A call with no response head by then MUST fail with code `timeout`. A call whose head has arrived MUST error its body with code `timeout` at the deadline, and route health counts nothing more for it. Without `callTimeoutMs`, no call times out.
- **Outcomes.** A call is *answered* when a response arrives, whatever its status; *timed out* when the call deadline fails it; *abandoned* when its caller aborts it; and otherwise *failed* when the worker's `fetch` rejects. An abandoned call rejects with its caller's abort reason. A call whose forwarded entries (§9.1, §9.4) or `anonOptions` (§9.3) the harness rejects fails before it is sent and counts for nothing, because the fault lies in its request.
- **Failed worker.** When a call fails because its worker has failed (§5), the harness MUST retire the worker, whether or not the call has an `isolationKey`.
- **Route health.** Route health counts calls without an `anonOptions.isolationKey` (§9.3) that is a string, which share the worker's one route. A call under a key counts for nothing: a worker that takes keys is a whole client, it builds its own routes again, and a host can move a call that fails to a new key (§9.3). A host that sends keys to a worker that does not isolate by them gives up route health. A call's *host* is the authority of its URL without any userinfo, in lowercase. The harness counts the calls waiting per host, the answered calls, and the failed and timed-out calls since the last answer, and keeps the set of hosts that failed or timed out since then. An answered call clears the count and set. When a counted call fails or times out, the harness MUST retire the worker if both of these hold, and MUST NOT retire it for that call otherwise, unless the worker has failed:
  1. the count since the last answer is at least 1 while no call has been answered, or at least 2 once one has;
  2. either the call timed out and no call was answered between its sending and its timeout, or every host with a call still waiting is in the set.

  Route health ignores abandoned calls: the call leaves the waiting calls but changes no count and no set. When one host fails while another might still answer, the fault lies with that endpoint, and replacing the worker cuts off the calls that work. A route that answered nothing for a whole call deadline has shown that no host still answers.
- **Retiring** closes the worker, which ends the calls still on it as §5 specifies for a closed worker; their outcomes count for nothing.
- **Logs.** `ReplacingWorker` offers no `acceptLog`. A harness that presents it as an `AnonRpcWorker`, such as through a C ABI worker handle, MUST fail `acceptLog` with `unsupported`.

### 5.2 Worker pools

Calls that must not be linked go over separate workers, and each worker costs memory and a route of its own. A harness MAY offer `WorkerPool`, which runs one `ReplacingWorker` per isolation group and counts every worker alive against one budget. A harness that offers it MUST implement it as this section specifies.

```ts
export class WorkerPool {
  constructor(options: {
    start: (signal: AbortSignal) => AnonRpcWorker | Promise<AnonRpcWorker>;
    callTimeoutMs?: number;
    readyTimeoutMs?: number;
    // The most workers alive at once, over every group and every spare.
    maxWorkers: number;
    // Workers kept started for groups that have none. Defaults to 0.
    spare?: number;
    // How long a group's worker may go with no call pending before it closes.
    idleCloseMs?: number;
  });

  // The group named `key`, made on first use; the same group until it closes.
  // `idleCloseMs` and `callTimeoutMs` override the pool's for a group this
  // call makes.
  group(key: string, options?: { idleCloseMs?: number; callTimeoutMs?: number }): WorkerGroup;

  // Closes every group and spare. Pending and later calls fail with `closed`.
  close(): void;
}

export type WorkerGroup = {
  fetch: typeof fetch; // this-bound
  ready(): Promise<void>;
  // Closes the group's worker and frees its place. Later calls fail with `closed`.
  close(): void;
};
```

- **Options.** The harness MUST refuse, with `unsupported`, a `maxWorkers` that is not a positive integer, a `spare` that is not an integer from 0 to `maxWorkers`, and a negative `idleCloseMs` or `callTimeoutMs`, the pool's or a group's. It refuses them at construction. A harness whose construction cannot finish synchronously, because its host API must first await something such as a platform directory, MAY instead fail the pool's first `group()`, `fetch` or `ready()` with that error.
- **Groups.** Each group MUST behave as a `ReplacingWorker` (§5.1) with the pool's `start` and `readyTimeoutMs` and with its own `callTimeoutMs`, or else the pool's, and two groups MUST NOT share a worker. After a group closes, its key refers to a new group. Which calls share a group is the host's policy.
- **Hash refusal.** A hash refusal (§5.1, Starting) from any group's or spare's start applies to the pool's later starts: until `close()`, the pool MUST NOT start another worker or spare, and every later `group()`, and every group start that has not started a worker, MUST fail with that same error. A group whose worker is already running or starting keeps it, and that worker meets its own hash check (§5.1, Starting).
- **Budget.** A worker is alive from when the pool starts it until it is closed, whether a group or a spare holds it. A start still pending when its worker is retired frees its place at once, so that a start that never settles cannot hold one. A worker that such a start returns later is closed when it arrives. The pool MUST NOT have more than `maxWorkers` alive.
- **Waiting.** A group that needs a worker while none is spare and the budget is spent MUST wait, first come first served, until a place frees: a group closes, a worker idles out, a worker is retired, or a drained worker closes. A freed place goes to the longest-waiting group before any spare. The wait counts toward that group's `readyTimeoutMs`. A caller's abort ends the wait for that call only.
- **Turnover.** While groups wait, the pool MUST drain groups that hold a worker, least recently used first (the group whose most recent `fetch` or `ready()` began longest ago), until each waiting group has a drained worker to take the place of. A drained group's later calls start its next worker, which waits for a place like any other. The drained worker closes, freeing its place, after every `fetch` and `ready()` on it has settled and every response body from it has ended, or the group's `callTimeoutMs` after it was drained, whichever comes first. With `callTimeoutMs` set, a group that keeps its worker busy cannot starve a group that waits. A group with a longer `callTimeoutMs` can hold its place that much longer.
- **Spares.** From the first `group()` call on, the pool keeps up to `spare` workers started while the budget allows and no group waits. A group that needs a worker MUST take a spare when there is one, ready or not, and the pool then starts another. The pool closes a spare that fails, or is not ready within `readyTimeoutMs`, before a group takes it. Its place frees without a new spare starting in its stead, so that a start that keeps failing does not loop.
- **Idling.** With `idleCloseMs`, a group's worker that has had no `fetch` or `ready()` pending for that long MUST be closed, freeing its place; the group's next call starts another. A response body still being read does not count as pending.
- **Closing.** `WorkerGroup.close()` closes the group's worker and frees its place. `WorkerPool.close()` closes every group and spare; groups waiting for a place and every later call, including `group()`, fail with `closed`.

## 6. Worker isolation

A conforming harness MUST run the worker such that it has no ambient access to:

- the host's DOM, storage, or cookies;
- wallet private keys or signing capability;
- the origin or identity of the host beyond what the host passes in calls.

A browser harness MUST run the worker in a Web Worker whose owning context is a null-origin (sandboxed, `allow-scripts` only) iframe, and MUST mediate all capability traffic across the `postMessage` boundary.

How that iframe is constructed is the harness's choice. Building it inline (`srcdoc` carrying a bootstrap script) asks nothing of the host and is the usual way. It is not always available: a `srcdoc` document is loaded from a local scheme, so it inherits the embedder's Content Security Policy, and a document can tighten that policy from within but cannot relax it. An embedder whose policy omits `'unsafe-inline'` (an MV3 browser extension, or any site with a strict `script-src`) cannot run such a bootstrap at all.

`WorkerInit.iframeUrl` (§5) serves those embedders. When it is present, a browser harness MUST load the null-origin document from that URL instead of constructing one, and:

- it MUST still apply the `sandbox="allow-scripts"` attribute, so that a document not otherwise served at an opaque origin is placed at one regardless;
- it MUST reject a URL that is not same-origin with the host document. A cross-origin bootstrap would put the isolation boundary in a third party's hands;
- the document at that URL MUST run the bootstrap the harness expects. What that bootstrap is is harness-defined; a harness SHOULD publish it as a file the host can serve unmodified, so that the two cannot drift.

`iframeUrl` grants the worker nothing: it sets only where the null-origin document comes from. A harness MUST NOT treat a document loaded this way as more trusted than one it constructed, and MUST deliver the bundle, the config and the capability port identically in both cases.

## 7. The capability API

The harness MUST implement `AnonRpcWorkerApi` for the worker:

```ts
export type AnonRpcWorkerApi = {
  signalReady(): void;
  signalFailed(reason?: { code?: string; message?: string }): void;
  acceptCall(opts?: { signal?: AbortSignal }): Promise<IncomingCall>;
  config: PlainValue;
  kps: KpsApi;
  storage: StorageApi;
  log: LogApi;
};

export const anonRpcWorker: AnonRpcWorkerApi;
```

The worker MUST call `signalReady()` when it is ready to fulfill fetch calls.

The worker MAY accept calls to fetch before it calls `signalReady()`. The harness MUST buffer incoming calls so that this is not necessary.

The worker MAY call `signalFailed(reason?)`: before `signalReady()`, to report that it cannot become ready (such as a bad configuration, an unreachable network, or an unsupported platform); or after it, to report an unrecoverable failure. The harness MUST then fail the worker: `ready` (if pending) MUST reject, and pending and future calls MUST fail, with an error carrying the `code` and `message` of `reason` (§12 discipline: host logic can branch on `code` but not on `message`). Failure is final: `signalReady()` after `signalFailed()`, and repeated `signalFailed()` calls, MUST be ignored.

### 7.1 Config

`config` carries the host's `WorkerInit.config` (§5) to the worker:

- The value MUST be a plain value (§9.4), copied as §9.4 describes. If it is not, the `AnonRpcWorker` constructor MUST throw a `TypeError`.
- The harness MUST treat config as opaque: it MUST NOT interpret it or alter its behavior based on it. Its schema is defined by the worker.
- `config` MUST be available from the worker's first instruction (before `signalReady()`), and MUST NOT change for the lifetime of the worker. The worker receives a copy: mutating it MUST NOT affect the host's value.
- When the host supplies no config, `config` MUST be `undefined`.

## 8. Inbound calls

```ts
export type IncomingCall =
  | FetchCall;
// future call kinds are added here, discriminated by `kind`

export type FetchCall = {
  kind: "fetch";
  url: string;
  requestInit?: AnonRequestInit;
  respond(response: AnonFetchResponse | Promise<AnonFetchResponse>): void;
};
```

- `acceptCall()` MUST resolve with the next inbound call and MUST NOT deliver a subsequent call until it is invoked again. So backpressure is implicit: the harness MUST NOT drop or reorder calls while the worker has not asked for the next one; it MUST queue them in arrival order. (This mirrors `KpsConn.acceptStream`, §10.1.)
- Calls MUST be delivered in the order the host issued them.
- If the `opts.signal` passed to `acceptCall()` aborts, the pending `acceptCall()` MUST reject with an abort error and MUST NOT consume a call.
- `respond()` MUST be called at most once per call. A second invocation MUST throw. Passing a rejected promise (or a promise that rejects) MUST fail the call and propagate failure to the host.
- The host's `fetch` then rejects with an error that has the worker error's `name`, `message`, and `code` when that is a string, and as its *details* a copy of each other own enumerable property of the worker's error whose value is a plain value (§9.4); a property whose value is not plain is left out, and no detail replaces the error's `name`, `message`, `code`, or `stack`. A JavaScript harness defines the details on the error as own properties; a harness whose host API has no such errors exposes them as a map. Host logic MAY branch on a detail as on `code`, so a worker SHOULD document the details it sets, such as tor-js's `torKind`, which tells an exit that failed to open a stream from a destination that refused it. Errors the harness hands *into* a worker carry no details, so nothing of the host's reaches the worker.
- New call kinds MUST be added as new members of the `IncomingCall` union with a distinct `kind`; a worker MUST ignore (and MUST NOT crash on) a `kind` it does not recognize, leaving such a call unanswered or explicitly failed.

## 9. Fetch call payloads

### 9.1 Requests

```ts
export type HeaderList = [name: string, value: string][];

export type ByteBody = Uint8Array | ReadableStream<Uint8Array>;

export type AnonRequestInit = {
  method?: string;                      // defaults to "GET"
  headers?: HeaderList;
  body?: ByteBody;
  redirect?: "follow" | "manual" | "error";  // defaults to "follow"
  signal?: AbortSignal;
  anonOptions?: AnonOptions;            // §9.3
  [key: string]: unknown;               // forwarded entries, below
};

// The host-side fetch (§5). Assignable to `typeof fetch`.
export type AnonFetch = (
  input: RequestInfo | URL,
  init?: RequestInit & { anonOptions?: AnonOptions },
) => Promise<Response>;
```

- `HeaderList` preserves header order and duplicates.
- A `ByteBody` that is a `ReadableStream<Uint8Array>` is single-consumption, applies normal stream backpressure, and MUST error if the underlying transfer fails or `signal` aborts.
- `signal`, when supplied, aborts the in-flight call (as in `fetch(url, { signal })`).

The harness builds `method`, `headers`, `body`, `redirect` and `signal` from the host's `input` and `init` as specified earlier in this section. Every other own enumerable string-keyed entry of the host's `init` is a **forwarded entry**: `anonOptions`, standard fetch fields this section does not model (such as `cache`, `credentials`, and `priority`), and keys the harness does not recognize.

- The harness MUST deliver each forwarded entry in `requestInit` under the same key, its value copied as a plain value (§9.4).
- If any forwarded entry's value is not a plain value, the host's `fetch` MUST reject with a `TypeError` and the call MUST NOT be delivered. The harness MUST NOT drop the entry and deliver the rest: an option lost without an error is worse than a failed call.
- Values are copied when `fetch` is called; a later mutation by the host MUST NOT affect the delivered call.
- When `input` is a `Request`, only `init` contributes forwarded entries.
- The harness MUST treat forwarded entries as opaque and MUST NOT log their values.
- A harness whose host API has no `init`, such as a C ABI, MUST take forwarded entries as a map from name to plain value beside the request, and apply the same rules to it. Where such an API has no `TypeError`, a map that holds a value that is not plain, or a name this section models, MUST fail the call with `unsupported` (§12).
- `ReplacingWorker` (§5.1) and each `WorkerPool` group (§5.2) MUST pass a call's forwarded entries to the worker in use unchanged.
- The harness MUST deliver every fetch call with exactly one `user-agent` header, its value empty, after the host's other headers, in place of any `User-Agent` header the host set, in any letter case. A platform's or host's User-Agent names the software making the call, which the destination could otherwise use to link calls that carry it. A worker that builds its own HTTP request sends the empty value; one that passes the call to a browser's `fetch` makes the browser drop the header or, for a cross-origin call, ask for it in a CORS preflight, which the destination must allow.

### 9.2 Responses

```ts
export type AnonFetchResponse = {
  status: number;
  headers: HeaderList;
  body: ByteBody;
  url?: string;         // final URL after followed redirects
};
```

- When `body` is a streaming `ByteBody`, the call is not complete until the body stream closes or errors; `respond()` returning does not mark completion. A harness MUST keep the transfer alive until the body is drained or aborted.

A *native lane* is a worker whose code is part of the harness, such as one that a native library compiles in, rather than a bundle the harness runs. A native lane, and a bundle that builds its own HTTP request, decode gzip for the host, as a browser's `fetch` does:

- When the call's headers hold neither `Accept-Encoding` nor `Range`, in any letter case, the request MUST carry `Accept-Encoding: gzip`. A call that sets `Accept-Encoding` gets the response's bytes as they came.
- The worker decodes a response to a request that carried that header when the response has a body and its `Content-Encoding` is one value, `gzip` or `x-gzip` in any letter case. The delivered body MUST then be the decoded bytes, and the delivered headers MUST omit `Content-Encoding` and `Content-Length`. A response with another coding or a list of codings, and a response with no body (to `HEAD`, or with status 204 or 304), is delivered as it came.
- The decoder MUST read a body of several gzip members as their decoded bytes in order. A body that ends inside a member, or that holds a bad member or bytes after a member that don't start one, MUST fail with `protocol-error`.
- Decoded bytes past 1 MiB that are also past 128 times the encoded bytes read MUST fail with `too-large`. The decoder MUST hold a bounded window, not the body.
- A worker that passes the call to a browser's `fetch` gets this from the browser.

### 9.3 Anon options

`anonOptions` is addressed to the worker, not the destination: it says how to carry the call. The harness forwards it as a whole (§9.1), including keys it does not recognize, so a harness written against an earlier version of this specification still delivers options defined later.

```ts
export type AnonOptions = {
  isolationKey?: string;
  [key: string]: PlainValue;  // reserved for future versions of this specification
};
```

`isolationKey` expresses the host's intent that calls made under different keys not be linkable to one another: that they appear as if made by unrelated clients. Calls without an `isolationKey` are treated as sharing one further key, distinct from every other. Calls under the same key carry no such intent.

Whether and how a worker acts on this intent, and how much separation it achieves, is up to the worker.

A failed call is an *exit failure* when its error's `torKind` detail (§8) gives a Tor failure on the way to the destination: the circuit's exit did not open the stream, such as Arti's `RemoteStreamError` or `ExitTimeout`, the stream was lost before any of the request was sent, such as `RemoteStreamClosed` during the TLS handshake, or the circuit to the exit failed, such as `CircuitCollapse` or `TorNetworkTimeout`. A host can send it again under a new key, as Tor moves a stream whose exit failed to a new circuit. A stream that opened can also end with some of these kinds after the request was sent, so a host sends again only a call that is safe to repeat.

### 9.4 Plain values

A **plain value** is one that crosses any harness boundary (`postMessage`, an interpreter such as QuickJS, a process boundary) with the same result. It is one of:

```ts
export type PlainValue =
  | undefined | null | boolean | number | string
  | Uint8Array | ArrayBuffer
  | PlainValue[]
  | { [key: string]: PlainValue };
```

with these rules, which a harness MUST apply when copying:

- **Numbers** are delivered exactly, including `NaN`, `±Infinity` and `-0`.
- **`Uint8Array`**, including subclasses (such as Node's `Buffer`), is delivered as a plain `Uint8Array` holding only the bytes of the view. **`ArrayBuffer`** is delivered as a new, non-resizable `ArrayBuffer` holding its bytes. `SharedArrayBuffer`, detached buffers, other typed arrays and `DataView` are not plain values.
- **Arrays** are delivered with the same length; holes and `undefined` elements are delivered as `undefined`. Non-index properties are not copied.
- **Objects** MUST have `Object.prototype` or `null` as their prototype. Only own enumerable string-keyed properties are copied, each delivered as an own data property of an ordinary object (so a `"__proto__"` key never sets a prototype). A property whose value is `undefined` is delivered as a property whose value is `undefined`.
- Plain values are not recursive: a value that contains itself is not a plain value, and a harness MUST detect it and reject it rather than loop or exhaust its stack. A value reachable more than once without a cycle is delivered as independent copies.
- Anything else (functions, symbols, `BigInt`, `Date`, `Map`, `Blob`, class instances) is not a plain value.

Wherever this specification requires a plain value, a value that is not one MUST be rejected with a `TypeError`. A harness MAY likewise reject plain values that exceed implementation-defined bounds on size or nesting depth.

## 10. KPS transport

KPS provides secure, multiplexed byte streams to a peer identified by a certificate hash. The worker-facing API is connection-first, and tracks the KPS specification, version `^0.2.1` (§15); a harness MUST implement KPS behavior compatible with that version.

```ts
export type KpsAddr = string;  // "<ip>:<port>:<certhash>", e.g. "192.0.2.1:4242:uEi..."
                               // IPv6 hosts are bracketed: "[<ipv6>]:<port>:<certhash>"

export type KpsApi = {
  dial(addr: KpsAddr, opts?: KpsDialOptions): Promise<KpsConn>;
  openStream(addr: KpsAddr, opts?: KpsDialOptions): Promise<KpsStream>;
};

export type KpsDialOptions = { signal?: AbortSignal };
export type KpsOpenStreamOptions = { signal?: AbortSignal };
```

- A `KpsAddr` pins the peer's self-signed certificate by hash; no certificate authority or domain name is involved. A harness MUST authenticate the peer against the pinned hash and MUST fail the dial if it does not match.
- `dial()` MUST establish a secure multiplexed connection. `openStream(addr)` is shorthand similar to `dial(addr).then(c => c.openStream())`, but also closes the underlying connection when the stream is closed.
- A harness MAY implement KPS over WebRTC (browser) or QUIC (native). The worker SHOULD NOT be affected by the underlying transport.

### 10.1 Connections

```ts
export type KpsConn = {
  remoteAddress: { ip: string; port: number };
  openStream(opts?: KpsOpenStreamOptions): Promise<KpsStream>;
  acceptStream(opts?: { signal?: AbortSignal }): Promise<KpsStream>;
  sendDatagram(data: Uint8Array, opts?: { signal?: AbortSignal }): Promise<void>;
  receiveDatagram(opts?: { signal?: AbortSignal }): Promise<Uint8Array>;
  close(reason?: KpsReason): Promise<void>;
  closed: Promise<KpsConnCloseInfo>;
};
```

- `remoteAddress` is the peer's UDP endpoint as observed at connection establishment (on the dial side, the dialed endpoint) and MAY change over the connection's life (path migration, ICE renomination). It is informational (for example, per-IP policy) and MUST NOT be treated as authentication: trust derives solely from the pinned certificate hash.
- `acceptStream()` accepts a stream opened by the peer, following the same one-at-a-time, ordered, no-drop discipline as `acceptCall` (§8).
- `sendDatagram()`/`receiveDatagram()` MUST always be present: every connection supports datagrams, so a worker need not feature-detect. Their semantics are given in §10.3.
- `close()` MUST invalidate all streams and datagram operations on the connection. `closed` MUST resolve (not reject) on orderly or failed shutdown, carrying `KpsConnCloseInfo`.

### 10.2 Streams

A KPS stream is an unnamed, reliable, ordered, bidirectional byte stream. Write boundaries are not preserved: if one side writes `hello` then `world`, the peer observes the bytes `helloworld` in arbitrary chunking. Application protocols, routing, framing, and request/response semantics are the worker's responsibility, layered on top of the stream bytes.

```ts
export type KpsStream = {
  readable: ReadableStream<Uint8Array>;
  writable: WritableStream<Uint8Array>;
  closeWrite(): Promise<void>;
  cancelRead(reason?: KpsReason): Promise<void>;
  resetWrite(reason?: KpsReason): Promise<void>;
  close(reason?: KpsReason): Promise<void>;
  closed: Promise<KpsStreamCloseInfo>;
};
```

The lifecycle is QUIC-inspired but is not a QUIC API mapping:

- `closeWrite()`: gracefully finish the local write half; the peer MUST eventually observe EOF after all previously written bytes. It is equivalent to closing `writable`.
- `cancelRead(reason?)`: stop wanting inbound bytes; not graceful EOF. Where the transport supports it, the peer SHOULD be told to stop sending.
- `resetWrite(reason?)`: abort the local write half; the peer observes a stream error rather than EOF, and previously buffered bytes MAY be lost.
- `close(reason?)`: clean up both halves using the best available transport semantics.

A harness MUST NOT expose stream IDs, connection IDs, QUIC transport parameters, 0-RTT, connection migration, version negotiation, or detailed flow-control knobs.

### 10.3 Datagrams

Datagrams are connection-level, unreliable, unordered, message-oriented, and size-limited, and are kept separate from streams. There is no notion of an "unreliable stream". They are sent and received directly on the connection (§10.1):

- `sendDatagram()` resolving means the harness accepted the datagram for best-effort sending, not that the peer received it.
- `receiveDatagram()` resolves with the next inbound datagram. While no receive is pending, a harness MUST buffer inbound datagrams in a bounded buffer with a defined overflow policy (for example, drop-oldest); because datagrams are unreliable, dropping on overflow is permitted.
- If the `opts.signal` passed to `receiveDatagram()` aborts, the pending receive MUST reject with an abort error and MUST NOT consume a datagram.

## 11. Storage

```ts
export type StorageKey = string;

export type StorageApi = {
  get(key: StorageKey, opts?: StorageReadOptions): Promise<Uint8Array | undefined>;
  set(key: StorageKey, value: Uint8Array, opts?: StorageWriteOptions): Promise<void>;
  delete(key: StorageKey, opts?: StorageWriteOptions): Promise<void>;
  has(key: StorageKey, opts?: StorageReadOptions): Promise<boolean>;
  list(opts?: StorageListOptions): AsyncIterable<StorageKey>;
  clear(opts?: StorageClearOptions): Promise<void>;
};
```

Storage is asynchronous and binary-first.

- A harness MUST scope storage to the address of the worker's specifier contract. A worker MUST NOT be able to read or write other storage.
- `get()` MUST resolve to `undefined` for an absent key.
- Keys are plain strings with no harness-imposed structure. A worker MAY adopt a delimiter convention (such as `"/"`) and use it with the `prefix` option of `list()` and `clear()`.
- `list()` is async-iterable so a harness MAY page internally. `clear({ prefix })` MUST remove only matching keys; `clear()` with no prefix MUST clear the worker's entire namespace and nothing outside it.

## 12. Error model

- Operation failures surface as rejected promises, and as errors on the relevant `readable`/`writable` streams.
- Where a structured reason is available it MUST carry a `KpsErrorCode` and MAY carry a human-readable `message`. `message` is diagnostic and MUST NOT be parsed for control flow.

```ts
export type KpsErrorCode =
  | "cancelled" | "closed" | "reset" | "timeout" | "network-error"
  | "protocol-error" | "unsupported" | "too-large" | "queue-full"
  | "permission-denied" | "internal-error";

export type KpsReason = { code?: KpsErrorCode; message?: string };
export type KpsConnCloseInfo = { ok: boolean; reason?: KpsReason };
export type KpsStreamCloseInfo = { ok: boolean; reason?: KpsReason };
```

- The `closed` promises on connections and streams MUST resolve (not reject) so that orderly shutdown is observable distinctly from operation failure; `ok` indicates whether shutdown was clean.

## 13. Logging

```ts
export type LogApi = {
  debug(...args: LogArg[]): void;
  info(...args: LogArg[]): void;
  warn(...args: LogArg[]): void;
  error(...args: LogArg[]): void;
};

export type LogArg =
  | string | number | boolean | null | undefined
  | Uint8Array
  | LogArg[]
  | { [key: string]: LogArg };
```

The log API is console-like but does not promise browser `console` semantics.

- Log calls are best-effort diagnostics. A worker's correctness MUST NOT depend on log delivery, ordering, formatting, or side effects.
- Arguments MUST be treated as serialized or snapshotted at call time. A worker MUST NOT assume object identity, prototypes, getters, stack capture, or live inspection.

### 13.1 Delivery to the host

A host reads log entries by calling `acceptLog()` (§5). The host pulls, one
entry per call; the harness MUST NOT require a host to read them at all.

- Each retained entry MUST be delivered to exactly one `acceptLog()` caller.
- Delivery SHOULD preserve the order in which the worker made the log calls.
- A harness MAY redact an entry's arguments.
- A harness SHOULD bound how many undelivered entries it retains. Entries MAY be dropped after that bound is reached, which is the one place where a harness is permitted to lose a log call it has already accepted from the worker.
- An aborted `acceptLog()` MUST NOT consume an entry.
- Entries retained when the worker fails or is closed MUST remain deliverable; `acceptLog()` rejects once they are drained. The last entries often explain why the worker failed.

Where a harness routes entries no host ever collects is not specified.

## 14. Security considerations

- The security model depends on the isolation in §6: a compromised worker bundle must not be able to exfiltrate wallet secrets or browser state. Harness authors MUST treat worker code as untrusted.
- Hash pinning (§4) is the supply-chain control. A host that executes bytes without verifying `workerHash()` voids the security model.
- Because KPS pins peers by certificate hash (§10), trust derives from the pinned hash, not from CA/DNS; the source distributing an address is untrusted.
- Log arguments can carry sensitive bytes. A harness MAY redact an entry's arguments before it delivers the entry (§13.1), so that secrets don't reach host logs.
- `anonOptions.isolationKey` (§9.3) states an intent, not a guarantee: a worker that does not act on it might carry calls under different keys on one route, where they can be linked. A host that relies on the separation can require a bundle hash (§5) whose handling of the key it knows.

## 15. References

- [anon-rpc proposal article](https://privreads.ethereum.foundation/feed/anon-rpc/)
- [KPS (Key Pinned Streams)](https://ethereum.github.io/kps/): the wire protocol and behavioral contract are defined in the project's [`SPEC.md`](https://github.com/ethereum/kps/blob/main/SPEC.md); §10 tracks KPS specification version `^0.2.1`.
- RFC 2119, RFC 8174: requirement-level keywords.

## Appendix A: Design rationale (non-normative)

### An API, not a message protocol

The sandboxed worker communicates with the host through messaging, but this specification standardizes a wrapped API rather than the messages themselves. The API is easier to specify, easier to use, and leaves the wire encoding as an implementation detail of each harness:

```ts
// standardizing the messages would look like this…
addEventListener("message", async (ev) => {
  if (ev.data.type === "fetch") {
    const response = await anonymousFetch(ev.data.url, ev.data.requestInit);
    postMessage({ type: "fetch-result", response });
  }
});

// …instead, the worker writes this (§7–§8)
while (true) {
  const call = await anonRpcWorker.acceptCall();
  switch (call.kind) {
    case "fetch":
      call.respond(anonymousFetch(call.url, call.requestInit));
      break;
  }
}
```

`IncomingCall` is discriminated by `kind` so future call kinds can be added without growing the accept surface.

### Why KPS is a built-in capability

Granting the worker `kps` (§10) removes the temptation to give the worker code a full-page iframe so it can reach WebRTC directly, which would unnecessarily lock implementations to the web. KPS server listeners accept both WebRTC and QUIC clients, so a non-web harness uses QUIC, and the worker runs the same code over either transport.

### Per-call options

Per-call options (§9.1, §9.3) cross as entries of `init` rather than as request headers. A worker that does not know a header forwards it to the destination, which then learns that the caller uses anon-rpc; an entry of `init` stays within the harness and the worker. The motivating case is an isolation key: a worker running an onion-routing client can give each key circuits of its own, so that one worker serves several identities whose calls a destination cannot link. Each new key builds circuits, and each build can stall, so a key per identity (an account, or an operation and its receipt polls) serves better than a key per request.

Options this specification defines sit in one namespace, `anonOptions`, which a harness forwards whole, so a harness built against an earlier version still carries options defined later. A value that is not plain fails the call rather than being dropped, because a host that asked for separation and silently did not get it is worse off than one whose call failed.
