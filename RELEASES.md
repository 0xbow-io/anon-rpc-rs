# Releases

Changes to the native packages by release: the Rust crate, the C ABI, and
the Node, Swift, Kotlin, Flutter, and React Native packages, and from
0.5.0-beta.1 the [browser Tor worker](impl/tor-worker/). Every
first-party package shares the workspace version and is released under one
tag. The [browser harness](impl/browser-harness/CHANGELOG.md) and the
[browser extension harness](impl/browser-extension-harness/CHANGELOG.md)
keep their own changelogs, and specification changes are in the
[specification changelog](CHANGELOG.md).

## 0.5.0-beta.1 (unreleased)

### Rust

- **Changed: Tor runs on a first-party Tor client.** `AnonRpcWorker::tor`
  runs `anon-rpc-tor-native` in place of Arti, and Arti, tokio and their
  dependencies leave the tree. Failures keep the status codes and the
  `torKind` names that Arti's `ErrorKind` gave them. Workers on the same
  directories in one process share one client, as before, and it closes
  with the last of them. The client locks `state_dir/state.lock` and
  writes the state; a client in another process reads it. The first start
  after the upgrade reads beta.3's guards, build times and directory cache
  from Arti's files, so it keeps its guards and doesn't download the
  directory again. It then removes Arti's directory cache and keeps Arti's
  state files.
- **Changed: a Tor stream whose exit stays silent moves to another
  circuit.** An exit gets 10 seconds to answer a stream's `BEGIN`. The
  client then ends the stream there and begins it again on another
  circuit, as C tor does, within the request's 60 seconds. beta.3, on
  Arti, failed the request after those 10 seconds. A request that no exit
  answers fails with `torKind` `RemoteNetworkTimeout`.
- **Changed: a plain `http` call whose exit refuses the stream has no
  `torKind`.** The client writes the request in `DATA` cells right
  behind `BEGIN`, as C tor's optimistic data does, so the request has
  left when the refusal arrives. The call fails with `network-error` and
  `Error::is_tor_exit_failure()` returns false. beta.3 waited for
  `CONNECTED` and gave it Arti's kind. A stream lost after the request may
  have left has none, as in beta.3.
- **Fixed: an `https` call that loses its Tor stream during the TLS
  handshake has a `torKind`.** An exit that answered `CONNECTED` and then
  dropped the stream, or a circuit that collapsed, failed the call with
  only `network-error`, so `Error::is_tor_exit_failure()` returned false
  although none of the request had left. The call now carries the Tor
  error's name, or `RemoteStreamClosed` when the stream closed without an
  error. An HTTP/2 call that never left a lost connection carries it too.
  The browser Tor worker does the same.
- **Added: a call timeout for one pool group.** `WorkerPool::group_with`
  takes a key and `GroupOptions`, whose `idle_close` and `call_timeout`
  replace the pool's for that group. It replaces `group_with_idle_close`.
  Node, React Native, Swift, Kotlin and Flutter take the same option in
  `group`. Before, a pool's call timeout applied to all its groups, so a
  pool that ended a short call after 90 seconds also ended a large
  download then.
- **Changed: a Tor worker that isn't ready in time gives the reason's
  `torKind`.** The `timeout` error carries the kind of the bootstrap's last
  failure, such as `ClockSkew`, unless it's the kind of an exit failure.
  Before, only the message gave the reason.
- **Removed: the native worker-bundle host.** `AnonRpcWorker::new`,
  `AnonRpcWorker::from_bundle`, the QuickJS sandbox, KPS over QUIC and the
  SQLite storage are gone. The browser lanes still run bundles by address.
- **Changed: `fetch` takes `anon_rpc::Request` and returns
  `anon_rpc::Response`.** `Request`, `Response`, `Parts`, `Method`,
  `Headers`, `Redirect`, `RequestFields`, `Body` and `Stream` are defined
  in the crate, and `fetch`, `ready` and `accept_log` are plain async
  functions on std futures. A caller builds a request with
  `Request::get(url)` or `Request::post(url)`, sets `redirect` and
  `fields` on it in place of request extensions, and reads the final URL
  with `Response::url`. `Body::bytes` reads a body to its end.
- **Changed: direct fetches run on first-party HTTP/1.1, TLS and I/O
  crates.** hyper, rustls, webpki-roots, url, dirs and tracing leave the
  dependency tree of `anon-rpc`. Each worker runs one network thread.
- **Moved: the tower service and the alloy transport.** `anon-rpc-tower`
  serves a worker as a `tower_service::Service` over `http::Request`, and
  `anon-rpc-alloy` provides `AnonRpcTransport::new(worker, url)` in place
  of `AnonRpcWorker::alloy_transport` and the `alloy` feature.
- **Added: `TlsRoots` and `AnonRpcWorker::tor_with_roots`,** so the
  workers of a pool share one parsed copy of the Mozilla roots.
- **Added: TLS 1.2 for servers without TLS 1.3,** with `secp256r1` among
  the offered groups.
- **Removed: the tracing echo of the worker log.** Read the log with
  `accept_log`.
- **Removed: TLS session resumption.** Every connection makes a full
  handshake, so a server cannot link two connections through a resumed
  session.
- **Changed: `AnonRpcWorker::direct_for_tests` needs no feature.** The
  `test-route` feature no longer gates it, so the packages can start it.

### Every native package

- **Added: the Nym mixnet.** `AnonRpcWorker.nym()` starts a worker that
  sends its calls through the Nym mixnet, with a client written in this
  repository. TLS to your RPC provider runs in your process. The client
  accepts a network directory only when two of the network's three signers
  signed it. It sends cover traffic at the rate that Nym recommends, or
  less with the `reduced` cover, and closes 90 seconds after its last
  connection. Rust starts it with `AnonRpcWorker::nym`, and
  the C ABI with `anon_rpc_worker_nym`.
- **Added: the Nox demo network.** `AnonRpcWorker.nox()` starts a worker
  over Nox, a testnet of 10 nodes that one team runs. That team could link
  your calls to your IP address, so use it to try the network and not to
  protect anyone. Rust starts it with `AnonRpcWorker::nox`, and the C ABI
  with `anon_rpc_worker_nox`.
- **Added: `nymKind` and `noxKind` in an error's details.** They tell why
  a network failed a call, as `torKind` does for Tor. A call that can't
  use the network you chose fails, and never goes out over another
  network or directly. Replacing workers and pools take `nym` and `nox`
  starts.
- **Added: HTTP/2 for `https` calls.** Calls to the same origin and
  isolation key that wait together offer `h2` and `http/1.1`, and when the
  server picks `h2` they share one connection, each on its own stream. A
  call alone at its origin offers only `http/1.1`, unless calls there came
  in a group before. A connection never carries two isolation keys or two
  origins, and `http` calls stay on HTTP/1.1. A shared connection that
  hears nothing for 15 seconds sends a PING, and fails its calls with
  `timeout` after 30 seconds without a byte.
- **Changed: calls ask for gzip and return the decoded body.** A call
  whose headers set neither `Accept-Encoding` nor `Range` goes out with
  `Accept-Encoding: gzip`. When the response has a body and its
  `Content-Encoding` is `gzip` or `x-gzip` alone, the worker decodes the
  body and drops `Content-Encoding` and `Content-Length` from the response
  headers. A body cut inside a gzip member or holding a bad one fails with
  `protocol-error`, and one that decodes past 1 MiB and 128 times its
  encoded bytes fails with `too-large`. A call that sets `Accept-Encoding`
  gets the response's bytes and headers as they came. SPEC §9.2 states the
  rule.
- **Added: a direct worker for tests.** Each package starts a worker that
  sends every call straight from the device, without Tor, as
  `AnonRpcWorker::direct_for_tests` does. The C ABI starts it with
  `anon_rpc_worker_direct`, and the Node, Swift, Kotlin, Flutter and React
  Native packages with `AnonRpcWorker.direct()`. A replacing worker or a pool takes the start
  `{"direct": true}`, or the package's `direct` start. Its calls reach
  loopback and private networks and it anonymizes nothing, so use it only
  in tests. The React Native web entry has no direct worker.
- **Removed: the address and bundle constructors.** Node, Swift, Kotlin,
  Flutter and React Native start workers with `tor()` and `direct()`. A
  replacing worker or a pool takes the `tor` or `direct` start, and a
  `specifier` or `bundle` start fails with `unsupported`. React Native's
  web entry still starts bundles by address.
- **Changed: the libraries hold no path of the machine that built them.**
  A toolchain with the `rust-src` component put its home directory, with
  the account name in it, into the standard library's panic messages, and
  the macOS Node add-on carried its build directory as its install name.
  The shared libraries also ship without their local symbols. The Node
  add-on for macOS is 13% smaller, and the Flutter library 13% smaller on
  macOS and 18% on Android.

### C ABI

- **Changed: ABI version 4.** `anon_rpc_worker_new`,
  `anon_rpc_worker_from_bundle`, the provider exports and the plain HTTP
  provider are removed, with `ANON_RPC_INIT_SPECIFIER` and
  `ANON_RPC_INIT_BUNDLE`. `anon_rpc_worker_replacing` and
  `anon_rpc_pool_new` take only their JSON and output pointers, without
  bundle bytes or a provider. `anon_rpc_worker_direct` is added.
- **Added: completion queues,** so one caller thread can serve every
  operation and body. `anon_rpc_queue_new`, `anon_rpc_queue_wait`,
  `anon_rpc_queue_close` and `anon_rpc_queue_free` manage a queue.
  `anon_rpc_operation_notify` and `anon_rpc_body_notify` post the caller's
  token to it once the operation's wait or the body's next read would not
  block, and `anon_rpc_body_try_read` reads without blocking when the next
  read would not block.
- **Added: `anon_rpc_functions`,** a table of every other export's address
  that opens with its size and `ANON_RPC_ABI_VERSION`, so a caller binds
  the library once.
- **Changed: the library runs on its own poll loop instead of tokio.** On
  iOS it declares the Core Foundation calls of the backup exclusion
  itself, so its iOS build links only first-party crates.

### Node

- **Changed: the add-on runs on Node-API and the poll loop,** in place of
  napi-rs and tokio. The JavaScript API is unchanged.

### Kotlin

- **Breaking: the OkHttp client moved to `io.0xbow:anon-rpc-rs-okhttp`.**
  `AnonRpcWorker.okHttpClient()` is now the extension function
  `anonrpc.okhttp.okHttpClient` in the new artifact, which the release's
  Maven repository carries beside `io.0xbow:anon-rpc-rs`; Java calls it as
  `AnonRpcOkHttp.okHttpClient(worker)`. Depend on the new artifact and
  import the function, and calls behave as before. `io.0xbow:anon-rpc-rs`
  depends on `kotlin-stdlib` and kotlinx-coroutines only, without OkHttp
  or Okio.
- **Changed: the wire codec reads and writes base64 with first-party
  code.** It takes only canonical, padded standard base64, as the Rust
  codec does. Okio's decoder also took URL-safe symbols, missing padding
  and bits set past the last byte, which the library's own documents never
  carry.
- **Changed: a build from source no longer needs cargo-ndk.** Gradle
  builds the static C ABI library for each ABI with Cargo alone, and CMake
  links it with the NDK as before. The React Native package's Android
  build runs the same Gradle build.

### Flutter

- **Breaking: the `package:http` client moved to `anon_rpc_rs_http`.**
  `AnonRpcWorker.client` and `AnonRpcClientException` are in the new
  package, a release asset beside `anon_rpc_rs`. Depend on it and import
  `package:anon_rpc_rs_http/anon_rpc_rs_http.dart`, and `worker.client`
  behaves as before. `anon_rpc_rs` no longer depends on `http`.
- **Changed: a build from source no longer needs cargo-ndk.** For
  Android, the build hook links the library with the NDK's clang wrapper
  for the target and the app's minimum API level.
- **Changed: `anon_rpc_rs` no longer depends on `package:ffi`.** It takes
  native memory from the C allocator through `dart:ffi`, and depends only
  on Flutter and the build hook's `hooks` and `code_assets`.

### Browser Tor worker

- **Added: a browser Tor worker on the first-party Tor client.**
  `impl/tor-worker` builds, reproducibly, a worker bundle that runs
  `anon-rpc-tor` in WebAssembly under the browser harnesses. It takes
  `config.gateways`, the KPS addresses of gateways that speak
  tor-js-gateway's `PROTOCOL.md`, bootstraps from the directory a gateway
  serves and checks it, and builds circuits through `CONNECT` tunnels on
  that gateway. An `https` call speaks TLS 1.3, or TLS 1.2 to a server
  without it. It signals ready once the directory is usable and a
  channel to a guard in the client's sample is open. Calls take HTTP/2
  and gzip as in the native packages, and calls under different
  `anonOptions.isolationKey` values never share a circuit.
- **Added: the browser Tor worker stores its directory.** It writes the
  directory documents it takes from the gateway or fetches over Tor to
  worker storage, and a later page starts from them while the client
  accepts the consensus, up to 3 days after its valid-until time. Guards
  and circuit-timeout state are stored as the client writes them. Every
  stored document is checked again when it loads, and a refused write
  costs only a later download.
- **Added: the browser Tor worker retries a gateway lost in transit.** A
  gateway that refuses the stream, resets it, times out or ends a body
  short of its `Content-Length` while the metadata or the archive
  downloads is asked again. The worker runs rounds over the gateways with
  Arti's `RetryDelay` from 1 s, for up to 60 s after the first such
  failure and at most 16 rounds, then fails the start with
  `network-error`. A gateway that serves a bad directory is dropped at
  once.
- **Added: one WebRTC connection per gateway.** Every gateway exchange
  and `CONNECT` tunnel is a stream on one KPS connection to that gateway,
  as in tor-js. A connection that closes resets its streams, and the next
  stream dials again.
- **Added: a specifier on mainnet,**
  `0x46c385EC40C59E97F52F9D9DC192A4d7fb392c7d`. `AnonRpcWorker.tor()` in the
  browser harness and on React Native's web lane runs the worker it pins,
  in place of tor-js. A single key held by 0xbow owns it.

## 0.4.0-beta.3 (2026-12-01)

### Every native package

- **Security: Tor runs on Arti 2.9.0** (arti-client 0.49.0). It drops the
  `bastet` directory authority, which the Tor Project removed over a
  possible network compromise, adds `sekhmet` in its place, and fixes a
  panic on a consensus's validity times (TROVE-2026-073). Beta.2 ran Arti
  2.7.0, which trusts `bastet`.
- **Fixed: a worker's `crypto.getRandomValues` refuses more than 65,536
  bytes** with `QuotaExceededError`, as Web Crypto does. It filled the
  first 65,536 and returned the rest of the buffer as it was, with no
  error.

### Rust

- **Removed: the patched `saturating-time`.** Arti uses saturating-time
  0.6.0, whose search for the earliest time ends on Windows. A dependent
  removes its `saturating-time` entry from `[patch.crates-io]` and keeps
  the `arti-client` one.
- **Changed: rquickjs 0.15 and Alloy 2.7.** The sandbox drains its job
  queue in one step, and the interrupt handler ends a guest that keeps
  queueing jobs past its deadline.

## 0.4.0-beta.2 (2026-11-02)

### Every native package

- **Changed: a replacing worker's call deadline runs to the end of the
  response body** (spec §5.1). A body still open at `call_timeout` fails
  with `timeout`, and the worker stays; route health counts nothing more
  for it. The deadline covered the response head only. A plain
  `AnonRpcWorker` keeps no deadline.
- **Changed: a refused bundle hash stops every start until `close`**
  (spec §5.1, §5.2). When the specifier pins a bundle other than
  `expected_worker_hash`, no other worker starts, and the call, every
  waiting call, and every later call and `ready` fail with the same error.
  In a pool, every later `group`, start and spare refill fails with it,
  and a group whose worker is already running or starting keeps it.
  The replacing worker started another worker and read the specifier
  again.
- **Changed: route health counts only calls without an `isolationKey`**
  (spec §5.1). A call under a key retires a worker only when the worker
  has failed. A key whose calls kept failing retired the worker, and closed
  every other key's calls on it.
- **Changed: every call carries one empty `user-agent` header** (spec
  §9.1), after the host's other headers, in place of any the host set.
  A host's User-Agent reached the destination.

## 0.4.0-beta.1 (2026-11-01)

### Every native package

- **Changed: route health is judged per isolation key** (spec §5.1). A
  replacing worker or pool group counts failures and answers per
  `anonOptions.isolationKey`, and calls without a key share one route, so
  one key's dead circuit retires the worker while other keys answer.
- **Changed: a Tor exit failure under an isolation key counts for nothing
  toward route health** (spec §5.1), so the worker stays while the host
  moves the call to a new key. A worker that had not answered was retired
  at its first exit failure. Without a key it counts as a failure.
- **Added: a failed call carries its error's details** (spec §8): every
  plain-valued property a worker's error sets beyond `name`, `code` and
  `message`. `Error::details()` in Rust, `details` on the wire `Failure`
  and on each package's error type.
- **Added: `tor()` reports Arti's error kind as `torKind`** in a failed
  call's details, and `isTorExitFailure` (Rust
  `Error::is_tor_exit_failure`) tells an exit that failed to open a stream,
  where a new `isolationKey` gets a new circuit, from a destination that
  refused it.
- **Changed: `RelayTooBusy` is a Tor exit failure**: an exit that ended
  the stream as hibernating or out of resources, which C tor retries on a
  new circuit. A failed fetch's exit-failure `torKind` comes from that
  attempt's stream failing to open, before any request byte was sent on
  it.
- **Changed: `tor()` opens a connection once.** A stream the exit fails
  to open fails the call with its `torKind`, and the host moves the call
  to a new `isolationKey` for a new circuit. It was opened once more on a
  new circuit, a retry Arti's own HTTP client does not make.
- **Changed: a request on a pooled connection is sent again only when
  hyper hands it back unsent**, on a new connection, once. A request that
  went out on a connection that then closed fails with `network-error`;
  it was sent again, so a server could receive it twice.
- **Changed: a connection idle for 15 seconds is dropped, not reused**, as
  ureq, Arti's HTTP client, drops one.
- **Changed: `tor()` uses vanguards** at Arti's default mode, lite: onion
  service circuits take their second hop from a small, long-lived set of
  relays, as C tor does by default.
- **Changed: state Arti cannot load is moved aside.** When a Tor client's
  persistent state is corrupted, the worker moves each
  `state/<name>.json` to `state/<name>.json.<n>`, logs a warning naming
  it, and starts a new client once, provided the process holds Arti's
  state lock. The worker failed with `permission-denied` until the files
  were removed by hand.
- **Fixed: a worker shares a live Tor client whose bootstrap failed.** It
  opened a second Arti client on the same directories, which ran without
  Arti's state lock and could not save state.
- **Changed: an obsolete-software verdict fails every later Tor worker in
  the process**, whatever its directories. It held for one client.
- **Changed: workers whose directories differ only by symlinks share one
  Tor client.**
- **Changed: a skewed clock fails `ready`.** When Arti reports its
  bootstrap blocked by clock skew, `ready` fails with `network-error`,
  `torKind` `ClockSkew`, and Arti's description in the message. The
  worker waited for a bootstrap that could not finish.
- **Changed: the default data root is the platform's local data
  directory** (`dirs::data_local_dir`), as Arti's default is. On Windows,
  Tor state and worker storage move from `AppData\Roaming` to
  `AppData\Local` without migration, so Tor chooses its guards once more.
  Other platforms are unchanged.
- **Changed: a worker on a default directory the platform cannot give
  fails with `unsupported`** before it touches the filesystem. It used a
  relative `anon-rpc` directory in the working directory.
- **Fixed: a worker's response status outside 200 to 599 fails the call
  with `protocol-error`**, as a browser's `Response` refuses it. A status
  from 100 to 199 or from 600 to 999 was passed to the host.
- **Changed: a worker's string cancel reason reaches a KPS peer as its
  message** (spec §12), as in the browser harness. It was dropped.
- **Fixed: a throw from a worker's timer, microtask or abort listener
  fails the worker** (spec §5), as a browser reports it as an uncaught
  error. The worker ran on. `reportError` is defined.
- **Fixed: a worker's 204, 205 or 304 response has no body**, as the
  Fetch standard's `Response` has none. A status is read as `Response`
  reads it, so a negative one fails the call with `protocol-error`; it
  was answered as 200.
- **Fixed: storage `list` and `clear` match a prefix that holds a NUL.**
  They matched nothing. A key or prefix that is not a string fails with
  `TypeError`, as in the browser harness; it was converted to a string.
- **Fixed: a response body cancelled after a partial read returns none of
  its remaining bytes** through the C ABI, as `cancel` documents.
- **Fixed: the sandbox releases a fired timer, a settled KPS request and a
  finished guest `fetch`.** Each was held until the worker closed.

### Node

- **Fixed: a request body write after its fetch failed reports that
  failure**, and an upload's producer is cancelled with it as an
  `RpcError`. It reported `cancelled`.
- **Fixed: a response body error repeats on every later read.** The next
  read ended the body as if it were complete.
- **Fixed: a collected request writer fails its body**, and a collected
  call cancels its task. The body ended cleanly, truncated, and the task
  ran on.
- **Fixed: an abort that lands as the response head arrives fails the
  fetch**, as `fetch` does. The fetch resolved.

### Swift and Flutter

- **Changed: a response body reads on one queue (Swift) or isolate
  (Flutter) into one buffer**, and a Flutter upload writes the same way,
  where each 64 KiB chunk started a thread or an isolate of its own.
- **Changed: on iOS the C ABI excludes each Tor state and worker storage
  directory a worker uses from backup**, a directory the caller passes
  included, creating it before the worker starts. A directory it cannot
  create or exclude fails the worker with `permission-denied`. The Swift
  and Flutter packages excluded only
  `Library/Application Support/anon-rpc`. Neither package passes a data
  root on iOS any more.
- **Changed: on macOS the Flutter package leaves the data and cache
  directories to the library, as Swift does**: `anon-rpc` under
  `~/Library/Application Support` and `~/Library/Caches`. It passed the
  app's own application-support and cache directories, so state kept
  there is not read from the new location.
- **Fixed: a Swift response body keeps its worker open.** Releasing the
  worker ended a body still being read.
- **Fixed: a Flutter fetch aborted as its response head arrives fails**,
  where it resolved, and a body whose isolate fails to start fails rather
  than hanging.

### Kotlin

- **Fixed: a streamed upload that starts after `close()` frees its request
  body.** It held the native handle.
- **Fixed: an OkHttp call cancelled as its response head arrives fails
  with `cancelled`.** It was answered.

### React Native

- **Fixed: closed replacing workers and pool groups release their native
  handles**, and closing a pool releases its groups. They stayed until the
  module was invalidated. A plain worker still keeps its handle until its
  retained log is read.
- **Fixed: concurrent calls and `ready` on one worker no longer leave
  stale tasks** in the native module.
- **Fixed: a fetch aborted while its request body is read starts no
  native fetch** and leaves no unhandled rejection.
- **Fixed: `expo run:android` builds an app that uses the package.** The
  config plugin adds the bundled Maven repository to the app's
  `build.gradle`; Gradle, configuring projects on demand, resolved the app
  before the module added it.
- **Fixed: once the native module is invalidated, provider requests
  answer as closed.** On iOS they waited for JavaScript that had gone; on
  Android they were sent to it. Native ids stay within a Java `int`.
- **The tor-js worker acts on `anonOptions.isolationKey` on the web** (spec
  §9.3). The tor-js specifier now pins tor-js 0.4.4, which gives each key
  its own circuits and TLS session cache, as `tor()` does on iOS and
  Android. One web worker can carry several identities.

## 0.4.0-alpha.8 (2026-10-26)

### Every native package

- **Fixed: a refused request keeps its replacing worker** (spec §5.1). A
  replacing worker or pool group checks a request's forwarded entries and
  `anonOptions` as its worker does, before the call counts toward route
  health. A request the worker refuses, such as one with an invalid
  `anonOptions.isolationKey`, fails with `unsupported` and leaves the
  worker in place. A worker that
  had not yet answered was retired at the first such call, and the calls
  still on it failed with `closed`.

## 0.4.0-alpha.7 (2026-10-26)

Implements spec 0.4.0, which adopts upstream anon-rpc 0.4.0's per-call
options in place of 0.3.5's worker-defined fields.

### Every native package

- **Changed (breaking): forwarded entries replace worker-defined fields**
  (spec §9.1). Every entry of a request's fields reaches an embedded worker
  bundle as a member of its `requestInit`, standard fetch fields such as
  `mode` included. A name §9.1 models (`method`, `headers`, `body`,
  `redirect`, `signal`) fails the request with `unsupported` instead of
  being left out. Replacing workers and pool groups pass them on.
- **Changed (breaking): the Tor worker reads `anonOptions.isolationKey`**
  (spec §9.3), a string of 1 to 256 bytes, for per-key circuits,
  connections, and TLS session caches. A top-level `isolationKey`, where
  0.4.0-alpha.6 read it, fails the request with `unsupported` rather than
  sending it without a key. The specification defines this option for every
  worker. The tor-js 0.4.3 bundle that the tor-js specifier pins ignores it,
  so on the web, keep each identity in a separate worker or pool group.
- **Added: every plain value crosses** (spec §9.4). A config value or a
  forwarded entry can hold `undefined`, an `ArrayBuffer`, and any number,
  `NaN`, the infinities and `-0` included, and arrives in the worker as it
  was sent. A non-finite config number no longer fails `ready`.
- **Changed: a response always reports its URL,** the request's when no
  redirect was followed and when an embedded worker gives none it can parse.
  Node returned an empty string there and the other packages the request
  URL; every package now returns the library's.
- **Fixed: methods are normalized for every package.** A request method is
  uppercased as the Fetch standard does (`post` becomes `POST`, so a 301 or
  302 rewrites it to `GET`), and `CONNECT`, `TRACE` and `TRACK` fail with
  `unsupported`. Only the JavaScript packages did this before.
- **Changed: budgets and deadlines follow one rule.** A replacing worker's
  or pool's deadline can be zero or more milliseconds, fractions included,
  and a worker budget or spare count must be a whole number. Anything else,
  `NaN` and the infinities included, fails with `unsupported` and the same
  message in every package. Swift rounded and Flutter truncated deadlines,
  and Kotlin, Node and React Native passed a negative one on.
- **Changed: the library places every default directory.** A start holds the
  app's data and cache roots, and the library puts Tor's state and cache and
  a worker's storage under them. The paths are where they were. A Kotlin
  start made at the wire level with no directories now lands in the app's
  directories through `WorkerStart.withAppRoots(context)` instead of the
  library's platform default.
- **Fixed: every package checks the library's ABI version** before making
  any handle, for every kind of worker and pool. Only the Swift and Kotlin
  Tor constructors checked it before, and Flutter never did.
- **Fixed: provider requests are answered concurrently** in the Swift,
  Kotlin and Flutter packages, as Node already did, so one slow read no
  longer delays every worker of a pool started from a specifier.
- **Fixed: a pool whose lifetime has ended no longer takes a spare** for a
  start, which closed the spare at once and wasted it.
- **Fixed (Kotlin, Flutter): failure JSON that does not parse is reported
  by its status,** as Swift reported it, instead of as `unsupported`.

### Rust (`anon-rpc`)

- **Changed (breaking): `Value` gains `Undefined` and `ArrayBuffer`,** and
  a `Number` can hold any `f64`.
- **Changed: `RequestFields` holds forwarded entries.** A name §9.1 models
  fails the request with `ErrorCode::Unsupported`.
- **Added: `WorkerPoolOptions::check`,** the budget check
  `WorkerPool::new` makes, for a host that checks options before it
  constructs.
- **Fixed: dependency advisories.** ctutils 0.4.6 and tokio 1.54.1 fix
  RUSTSEC-2026-0385 and RUSTSEC-2026-0386. The zstd 0.14.3, zstd-safe 8.2.0
  and zstd-sys 2.1.2 crates, which Tor's directory client uses for
  decompression, fix RUSTSEC-2026-0391, RUSTSEC-2026-0398, RUSTSEC-2026-0403
  and RUSTSEC-2026-0410.
- **Known issue: an iOS build with the `tor` feature needs libc 0.2.189.**
  libc 0.2.190 and later dropped iOS declarations that sysinfo 0.38 uses,
  and Arti requires sysinfo 0.38. Pin libc in your lockfile as the
  [crate README](crates/anon-rpc/README.md#ios) shows.
- **Changed (breaking): `anon-rpc-wire` budgets and deadlines are `f64`,**
  `ReplacingInit::options` and `PoolInit::options` return a `Result`, and
  `ResponseHead::url` and `BufferedResponse::url` are a `String`. Start
  documents gain `data_root` and `cache_root`.

### C ABI

- **Changed: a value's JSON gains tags** `{"undefined": true}`,
  `{"number": "NaN" | "Infinity" | "-Infinity" | "-0"}` and
  `{"arrayBuffer": base64}`, in config and in the `anon_rpc_worker_fetch`
  head's `fields`. The ABI version is unchanged.
- **Added: `anon_rpc_worker_fetch_buffered`,** which takes a whole request
  as `BufferedRequest` JSON (a request head and its body in base64) and
  answers with the whole response. A body that is not base64 fails with
  `unsupported`.
- **Fixed: a provider answer that does not parse fails the read** that
  asked for it, which used to wait forever.
- **Changed: start JSON gains `data_root` and `cache_root`,** and budgets
  and deadlines can be fractional numbers. The ABI version is unchanged.
- **Added: `anon_rpc_init_check`,** which checks a constructor's JSON as
  that constructor does, selected by an `ANON_RPC_INIT_*` kind, and starts
  nothing.

### Node (`@0xbow/anon-rpc-rs-node`) and React Native (`@0xbow/anon-rpc-rs-react-native`)

- **Changed (breaking): `fetch` forwards every key of its `init` that §9.1
  does not model,** copied when `fetch` is called. A value that is not a
  plain value rejects the `fetch` with a `TypeError` instead of being left
  out.
- **Changed (breaking): a `config` that is not a plain value throws a
  `TypeError`** from the constructor, instead of an `RpcError` with code
  `unsupported`. A `Uint8Array` over a detached buffer, or a detached
  `ArrayBuffer`, is not a plain value, as in the browser harnesses.
- **Fixed (React Native): forwarded entries reach the worker on iOS and
  Android.** Both native modules rebuilt each request from its head and
  left out its fields, so `anonOptions.isolationKey` never arrived. They
  now hand the request to the library whole. A body that is not base64
  fails with `unsupported` on both, where Android said `internal-error`.
- **Fixed (React Native): the iOS module closes every worker and pool when
  JavaScript reloads.** Both modules forget a closed worker after its
  retained log has been read. An iOS provider request with no listener is
  answered at once instead of waiting forever, as is an Android one made
  while JavaScript reloads. Provider answers pass to the library as they
  are, so both platforms refuse the same malformed answers.
- **Changed (Node): the package runs on Node 22.13 or later;** it
  required Node 24.
- **Fixed (React Native): the package type-checks against React Native
  0.88,** whose `NativeEventEmitter` types its listeners.
- **Fixed (React Native): the Android library sets its namespace by
  assignment,** so an app's build no longer warns about Groovy syntax that
  Gradle 10 removes.

### Swift (`AnonRpc`), Kotlin (`io.0xbow:anon-rpc-rs`) and Flutter (`anon_rpc_rs`)

- **Added: `AnonRpcValue` cases for `undefined` and `ArrayBuffer`**
  (`.undefined` and `.arrayBuffer` in Swift, `Undefined` and `ArrayBuffer`
  in Kotlin, `absent` and `ByteBuffer` in Dart), and numbers cross exactly.
  An exhaustive `switch` or `when` over `AnonRpcValue` needs the new cases.
- **Changed (breaking, Swift): `AnonRpcWorker.tor(config:)` throws** when
  the client cannot be made, as Kotlin's does, instead of stopping the
  process.
- **Changed (breaking, Kotlin): `TorConfig` is no longer a data class.**
  `TorConfig.default(context)` sets only the app's roots, and the library
  places Tor's directories under them, where they were. A config has no
  `stateDir` or `cacheDir` to read back, and no `copy`.
- **Changed (breaking): the generated wire types carry budgets and
  deadlines as `Double`** (`double` in Dart). The `WorkerPool` and
  replacing-worker constructors are unchanged.
- **Fixed (Kotlin): an operation cancelled as it finished keeps its
  result,** including the last log entry, instead of losing it.
- **Fixed (Kotlin): the OkHttp client honors a request's `Redirect` tag**
  (`Request.Builder.tag(Redirect::class.java, ...)`); it followed every
  redirect before.
- **Changed (Kotlin): the Android libraries build with NDK r30**
  (30.0.16248370). A build from source needs it, and cargo-ndk at commit
  `ee7329a` or later, as the [Kotlin README](packages/kotlin/README.md)
  shows.
- **Changed (Flutter): the `package:http` client throws
  `AnonRpcClientException`,** a `ClientException` that carries the error
  code and the worker's code.
- **Changed (breaking, Flutter): a malformed init throws from the
  constructor,** as in Swift and Kotlin: an invalid address, hash,
  config, chain ID, budget or deadline throws `unsupported` from the
  worker, replacing worker or pool constructor instead of failing `ready`
  and every call.
- **Changed (breaking, Kotlin): `AnonRpcWorker.Start.Specifier` and
  `Start.Bundle` also take a `Context`** in place of a storage directory,
  as the worker constructors do, and no longer expose their options as
  properties.
- **Fixed (Flutter): the build hook rebuilds the library** when any source
  file of the crates it is built from changes; it saw only files added or
  removed at the top of a crate.

### Browser packages

- **Added: `@0xbow/anon-rpc-rs-harness-core`,** the harness code that does
  not depend on where a harness runs, released with the two harnesses, which
  pin it exactly. Its tar file is a release asset, and installing a harness
  from release tar files now overrides it too, as the install steps show.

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
- **Added: worker-defined fields from the `init` of `fetch`,** read when `fetch`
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
- **Added: worker-defined fields from the `init` of `fetch`,** read when `fetch`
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
