# Releases

Changes to the native packages by release: the Rust crate, the C ABI, and
the Node, Swift, Kotlin, Flutter, and React Native packages. Every
first-party package shares the workspace version and is released under one
tag. The [browser harness](impl/browser-harness/CHANGELOG.md) and the
[browser extension harness](impl/browser-extension-harness/CHANGELOG.md)
keep their own changelogs, and specification changes are in the
[specification changelog](CHANGELOG.md).

## 0.4.0-alpha.6 (2026-10-22)

Implements spec 0.3.5.

### Every native package

- **Added: replacing workers and worker pools** (spec §5.1, §5.2). A
  replacing worker starts a worker on its first call and starts a new one
  when the worker's route stops carrying calls, as a route can carry nothing
  while its worker never fails. A pool runs one replacing worker per
  isolation group and counts every live worker, spares included, against a
  budget; a group that needs a worker past the budget waits, first come
  first served, while the least recently used group gives up its worker once
  that worker's calls and response bodies are done, or at the call deadline.
  Both start each worker the way one of the existing constructors does (Tor,
  specifier, or bundle), and the Rust crate runs the replacement rule and
  the budget for every package. A pool refuses a budget below 1, a spare
  count above it, or a negative idle time with `unsupported`.
- **Added: an expected worker hash** (spec 0.3.3). A host that has reviewed
  one bundle can require its hash; `ready` fails with `protocol-error`,
  before any bundle is fetched, when the specifier pins another. A value
  that is not `0x` and 64 hex digits is refused with `unsupported`.
- **Added: worker-defined fields** (spec 0.3.5, §9.3). A request can carry
  fields whose names and meanings the worker defines, and an embedded worker
  bundle receives them as members of its `requestInit`. A value is JSON or
  bytes; a name the Fetch standard's `RequestInit` defines is left out, and
  a non-finite number fails the request with `unsupported`. The Node and
  React Native packages leave out a value JSON cannot carry before it
  reaches Rust (see below). Replacing workers and pool groups pass them on.
- **Added: per-key isolation in the Tor worker.** A request whose fields
  hold `isolationKey`, a string of 1 to 256 bytes, gets circuits,
  connections, and a TLS session cache of its own, so one worker keeps
  several identities apart: requests with different keys, or with a key and
  without one, share none of them. Use one key per identity, such as an
  account, as each new key builds circuits. A worker keeps up to 4,096 keys;
  past that it forgets them all and drops their idle connections. Any other
  `isolationKey` that reaches the worker fails the request with
  `unsupported`; one the Node or React Native package leaves out, such as
  `NaN`, sends the request without a key. tor-js reads the same
  field once ethereum/tor-js#20 is released and its bundle is pinned; until
  then, web hosts keep one worker per identity.

### Rust (`anon-rpc`)

- **Added: `AnonRpcWorker::replacing(start, ReplacingOptions)` and
  `WorkerPool::new(start, WorkerPoolOptions)`,** with `WorkerPool::group`
  and `group_with_idle_close` returning an ordinary `AnonRpcWorker`, so the
  tower service and the alloy transport serve them unchanged.
- **Added: `WorkerInit::expected_worker_hash`.**
- **Added: the `RequestFields` request extension,** which carries a
  request's worker-defined fields.

### C ABI

- **Added: `anon_rpc_worker_replacing` and `anon_rpc_pool_new`,** which take
  a start document naming the input of `anon_rpc_worker_tor`,
  `anon_rpc_worker_new`, or `anon_rpc_worker_from_bundle`, and
  `anon_rpc_pool_group`, `anon_rpc_pool_close`, and `anon_rpc_pool_free`. A
  pool's group is a worker handle. The ABI version is unchanged.
- **Added: `expected_worker_hash` in the `anon_rpc_worker_new` document.**
- **Added: `fields` in the `anon_rpc_worker_fetch` head,** a map of
  worker-defined fields.

### Node (`@0xbow/anon-rpc-rs-node`)

- **Added: `ReplacingWorker`, `WorkerPool`, and
  `WorkerInit.expectedWorkerHash`.**
- **Added: worker-defined fields from `fetch`'s `init`,** read when `fetch`
  is called. A value that cannot cross is left out, and the call is still
  sent.
- **Changed: a malformed `specifierChainId` or `expectedWorkerHash` is
  refused with Rust's message** (`specifier_chain_id must be a positive
  integer`, `expected_worker_hash must be 0x and 64 hex digits`), or, for a
  value JSON cannot carry such as `null` or `1.5`, with `invalid
  SpecifierInit JSON`. The code is still `unsupported`.

### Swift (`AnonRpc`)

- **Added: `AnonRpcWorker.replacing(_:callTimeout:readyTimeout:)`,
  `WorkerPool(start:maxWorkers:spare:idleClose:callTimeout:readyTimeout:)`,
  and the `expectedWorkerHash` parameter.**
- **Added: `AnonRpcRequest.fields`.**

### Kotlin (`io.0xbow:anon-rpc-rs`)

- **Added: `AnonRpcWorker.replacing`, `WorkerPool`, and the
  `expectedWorkerHash` parameter.**
- **Added: `AnonRpcRequest.fields`.**

### Flutter (`anon_rpc_rs`)

- **Added: `AnonRpcWorker.replacing`, `WorkerPool`, and the
  `expectedWorkerHash` parameter.** Their constructors return at once, so
  an invalid budget fails each group's `ready` and calls with
  `unsupported`.
- **Added: `AnonRpcRequest.fields`.**

### React Native (`@0xbow/anon-rpc-rs-react-native`)

- **Added: `ReplacingWorker`, `WorkerPool`, and
  `WorkerInit.expectedWorkerHash`,** on iOS and Android through the Swift and
  Kotlin packages, and on web through the browser harness.
- **Added: worker-defined fields from `fetch`'s `init`,** read when `fetch`
  is called, on every platform. A value that cannot cross is left out, and
  the call is still sent.
- **Fixed: `new AnonRpcWorker({ address, ... })` works on the legacy
  architecture.** Since 0.4.0-alpha.2 it failed on iOS with `no such worker`
  and on Android with `expected dynamic type 'double', but had type 'null'`,
  because neither legacy bridge carries a null number. Every create now
  crosses to native code as one JSON document.
- **Changed: constructors throw native refusals at once.** A refusal from
  the Swift or Kotlin package, such as a malformed address, is thrown by the
  constructor or `WorkerPool.group()` as `RpcError`, instead of failing a
  later `ready` or `fetch`. A malformed `specifierChainId` or
  `expectedWorkerHash` is refused with the messages listed for Node.

### Dependencies

- rustls 0.23.46 (RUSTSEC-2026-0346 to RUSTSEC-2026-0349), ruzstd 0.9.1
  (RUSTSEC-2026-0344), rustls-webpki 0.103.16, and webpki-roots 1.0.10.
- `cargo audit` runs in CI. RUSTSEC-2023-0071 (rsa, through Arti) has no
  fixed release and is recorded in `.cargo/audit.toml`: a Tor client only
  verifies RSA signatures, which the advisory's timing attack does not
  affect.
