# Patched third-party code

## arti-client 0.47.0

`arti-client/` is `arti-client-0.47.0.crate` from crates.io (SHA-256 `43e6531f26fe6f44d71dabdc63b7845bae81547cc738aa942f0e3e482f776388`), unpacked unchanged apart from the files below. The published crate carries no licence files; its `Cargo.toml` declares `MIT OR Apache-2.0`. The root `Cargo.toml` points `arti-client` at this directory through `[patch.crates-io]`.

**Purpose.** When a Tor consensus lists a protocol this release lacks as required for clients, upstream's protocol-recommendation monitor calls `std::process::exit(1)` ([tpo/core/arti#1932](https://gitlab.torproject.org/tpo/core/arti/-/issues/1932)). A library embedded in a wallet must not end its host process. The patch records the error in the client instead. Every later bootstrap or connection attempt on that client, its isolated clients included, fails with it (`ErrorKind::SoftwareDeprecated`), and `anon-rpc` turns that into a terminal `unsupported` failure for each worker on the client. The patch adds no public API, so `anon-rpc` builds unchanged against upstream.

**Files touched.** `src/client.rs`.

**Removal.** Delete this directory, this entry and the `[patch.crates-io]` entry once an arti-client release no longer exits on this condition.

## saturating-time 0.5.0

`saturating-time/` is `saturating-time-0.5.0.crate` from crates.io (SHA-256 `a586db154f85f3faf78398c37b6792d71f99d2253d3277571e14f8a8c6e49a65`), unpacked unchanged apart from the files below. The published crate carries no licence files; its `Cargo.toml` declares `MIT OR Apache-2.0`. The root `Cargo.toml` points `saturating-time` at this directory through `[patch.crates-io]`.

**Purpose.** Arti's `tor-netdoc` computes a consensus's validity range with `SystemTime::saturating_sub`, which upstream evaluates as `checked_sub(d).unwrap_or(min_value())`. The first `min_value()` call searches for the earliest representable `SystemTime` by halving a step until `checked_sub` returns `None` at 1 ns. Windows counts `SystemTime` in 100 ns intervals and truncates a shorter step to zero, so `checked_sub` keeps returning the value it was given and the search never ends. It runs inside a process-wide `LazyLock`, so the first consensus parse spins one thread forever and every Tor client in the process stalls at bootstrap. The patch treats a step that returns the value unchanged like one that overflows, which ends the search at the clock's resolution, and computes the limit only when a saturation needs it (`unwrap_or_else`). Unix clocks have 1 ns resolution, so the limits found there are unchanged.

**Files touched.** `src/internal.rs`, `src/lib.rs` (the search, the two saturating operations, and the tests that assumed Unix's resolution and range).

**Removal.** Delete this directory, this entry and the `[patch.crates-io]` entry once a saturating-time release finds its limits on a clock coarser than 1 ns.

## @kpstreams/webrtc-client 0.2.1

`impl/browser-harness/src/host/kps-client/` holds `src/connection.ts`, `src/open-stream.ts` and `src/index.ts` from `kpstreams-webrtc-client-0.2.1.tgz` on npm (SHA-256 `c1fa6a30b79aa4ad1cd0703f24e7f86fbc6d61f420352af01b61adb6f76a7c80`), each under a header naming its origin, with the package's MIT `LICENSE` beside them. A `package.json` there names the package, so the harness's build lists it in `dist/THIRD-PARTY-LICENSES.md`. The harness bundles this copy into `dist/host.js` and depends on `@kpstreams/core` directly, so its consumers run the patched client.

**Purpose.** `dial` checked its signal once on entry and registered its `abort` listener only after setting up the offer and answer. A signal fires `abort` once, so an abort during that setup went unseen: the dial kept its `RTCPeerConnection` open until the handshake completed or failed (up to 15 s, or 11 s in Firefox), and a harness that closed a worker mid-download left that connection behind. A failure in that setup also left the peer connection open. The patch watches the signal from the moment the peer connection exists, races each setup step against it (a step in flight on a closed peer connection need never settle), checks it before the handshake wait, and closes the peer connection on any failure.

**Files touched.** `connection.ts` (`Connection.dial` and `#waitEstablished`, marked "anon-rpc-rs patch").

**Removal.** Delete the directory, this entry and its test (`impl/browser-harness/test/kps-client.test.ts`), and depend on `@kpstreams/webrtc-client` again, once a release observes an abort during dial setup.

## @kpstreams/server 0.2.1

`impl/third_party/kpstreams-server/` is `kpstreams-server-0.2.1.tgz` from npm (SHA-256 `6c4d06ea590950cd69866eca3a1441abf35cb62da72e610fcaa7e5bef79036a3`): its `dist/` JavaScript and type declarations without source maps, its `LICENSE` (MIT) and `README.md`, and a `package.json` made private, with its build scripts replaced by a test script. It is an `impl` workspace, so the end-to-end test's `@kpstreams/server` resolves to it. Nothing here is published.

**Purpose.** Two defects kept the end-to-end test off Firefox and off any OS but Linux:

- `listen` serves WebRTC behind a single-port relay that gives each client a loopback socket of its own, and the WebRTC backend answers each binding request with that socket as the client's XOR-MAPPED-ADDRESS. Chromium accepts the answer; Firefox never completes the connection. The relay now rewrites the address in each binding success response to the client's real one, and recomputes MESSAGE-INTEGRITY and FINGERPRINT. The integrity key is the backend's ICE password for the ufrag that the answered request named, matched by transaction ID and derived from the certhash.
- `listen` imports the QUIC backend, and with it `@infisical/quic`, whose native builds exist for Linux only. The backend now loads when used, and `listen` takes `quic: "if-available"`, which serves WebRTC alone, on the public port, where `@infisical/quic` has no native build; any other failure to load QUIC still fails `listen`.

**Files touched.** `dist/stun-rewrite.js` and its declarations (new), `dist/demux.js`, `dist/demux.d.ts`, `dist/listener.js`, `dist/listener.d.ts`, `package.json`; `test/stun-rewrite.test.mjs` and `test/demux.test.mjs` (new). Each change is marked "anon-rpc-rs patch".

**Removal.** Delete the directory, this entry, its line in `impl/package.json`'s workspaces and the negation in `.gitignore`, and depend on `@kpstreams/server` from npm again, once a release reports each client's own address in binding responses and loads QUIC only when used.
