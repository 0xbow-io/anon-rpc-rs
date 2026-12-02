# Patched third-party code

This repository carries patched copies of the following third-party packages. Each entry names the upstream release and its checksum, why the patch exists, the files it touches, and when to remove it.

## arti-client 0.49.0

`arti-client/` is `arti-client-0.49.0.crate` from crates.io (SHA-256 `47b3624d7bee91f821b04fe5412f561671e5500677781d3f070a2fa101a128b0`), unpacked unchanged apart from the files listed in this entry. The published crate carries no license files; its `Cargo.toml` declares `MIT OR Apache-2.0`. The root `Cargo.toml` points `arti-client` at this directory through `[patch.crates-io]`.

**Purpose.** When a Tor consensus lists a protocol this release lacks as required for clients, upstream's protocol-recommendation monitor calls `std::process::exit(1)` ([tpo/core/arti#1932](https://gitlab.torproject.org/tpo/core/arti/-/issues/1932)). A library embedded in a wallet must not end its host process. The patch records the error in the client instead. Every later bootstrap or connection attempt on that client, its isolated clients included, fails with it (`ErrorKind::SoftwareDeprecated`), and `anon-rpc` turns that into a terminal `unsupported` failure for each worker on the client. The patch adds no public API, so `anon-rpc` builds unchanged against upstream.

**Files touched.** `src/client.rs`.

**Removal.** Delete this directory, this entry and the `[patch.crates-io]` entry after an arti-client release handles this condition without exiting the process.

## @kpstreams/webrtc-client 0.2.1

`impl/browser-harness/src/host/kps-client/` holds `src/connection.ts`, `src/open-stream.ts` and `src/index.ts` from `kpstreams-webrtc-client-0.2.1.tgz` on npm (SHA-256 `c1fa6a30b79aa4ad1cd0703f24e7f86fbc6d61f420352af01b61adb6f76a7c80`), each under a header naming its origin, with the package's MIT `LICENSE` beside them. A `package.json` there names the package, so the harness's build lists it in `dist/THIRD-PARTY-LICENSES.md`. The harness bundles this copy into `dist/host.js` and depends on `@kpstreams/core` directly, so its consumers run the patched client.

**Purpose.** Upstream `dial` checks its signal once on entry and registers its `abort` listener only after it sets up the offer and answer. A signal fires `abort` one time, so an `abort` event during that setup goes unseen: the dial keeps its `RTCPeerConnection` open until the handshake completes or fails (up to 15 s, or 11 s in Firefox), and a harness that closes a worker mid-download leaves that connection behind. A failure in that setup also leaves the peer connection open. The patch watches the signal from the moment the peer connection exists, races each setup step against it (a step in flight on a closed peer connection need never settle), checks it before the handshake wait, and closes the peer connection on any failure.

**Files touched.** `connection.ts` (`Connection.dial` and `#waitEstablished`, marked "anon-rpc-rs patch").

**Removal.** Delete the directory, this entry and its test (`impl/browser-harness/test/kps-client.test.ts`), and depend on `@kpstreams/webrtc-client` again, after a release handles an `abort` event during dial setup.

## @kpstreams/server 0.2.1

`impl/third_party/kpstreams-server/` is `kpstreams-server-0.2.1.tgz` from npm (SHA-256 `6c4d06ea590950cd69866eca3a1441abf35cb62da72e610fcaa7e5bef79036a3`): its `dist/` JavaScript and type declarations without source maps, its `LICENSE` (MIT) and `README.md`, and a `package.json` made private, with its build scripts replaced by a test script. It is an `impl` workspace, so the end-to-end test's `@kpstreams/server` resolves to it. Nothing here is published.

**Purpose.** Upstream has two defects that keep the end-to-end test off Firefox and off every OS except Linux:

- `listen` serves WebRTC behind a single-port relay that gives each client a separate loopback socket, and the WebRTC backend answers each binding request with that socket as the client's XOR-MAPPED-ADDRESS. Chromium accepts the answer; Firefox never completes the connection. The patched relay rewrites the address in each binding success response to the client's real one, and recomputes MESSAGE-INTEGRITY and FINGERPRINT. The integrity key is the backend's ICE password for the ufrag that the answered request named, matched by transaction ID and derived from the certhash.
- `listen` imports the QUIC backend, and with it `@infisical/quic`, whose native builds exist for Linux only. The patched `listen` loads the backend only when used, and takes `quic: "if-available"`, which serves WebRTC alone, on the public port, where `@infisical/quic` has no native build; any other failure to load QUIC still fails `listen`.

**Files touched.** `dist/stun-rewrite.js` and its declarations (added), `dist/demux.js`, `dist/demux.d.ts`, `dist/listener.js`, `dist/listener.d.ts`, `package.json`; `test/stun-rewrite.test.mjs` and `test/demux.test.mjs` (added). Each change is marked "anon-rpc-rs patch".

**Removal.** Delete the directory, this entry, its entry in the `workspaces` list of the `impl/package.json` file and the negation in `.gitignore`, and depend on `@kpstreams/server` from npm again, after a release reports each client's real address in binding responses and loads QUIC only when used.

## @expo/cli 54.0.28

`packages/react-native/example-legacy/patches/` holds a Bun patch to `@expo/cli` 54.0.28 from npm (integrity `sha512-lql0oETgps4OZaewYb11jYvTu7K30CyVZqggPUMRX4sQU7nrnFdOnDgpWIj2TWnZBWgau5MftjwANVgSjJHjrg==`), which the legacy example's `patchedDependencies` applies at install. The example is unpublished, and nothing published depends on this package.

**Purpose.** `@expo/cli` 54 requires tar 7, whose synchronous stream extraction never completes after an entry fails ([GHSA-25mm-r35j-6hgm](https://github.com/advisories/GHSA-25mm-r35j-6hgm)). Only tar 8 has the fix, and tar 8 replaces the stream that `extract()` returned with a promise. The example overrides tar to 8, and the patch passes the archive to `extract()` as its input.

**Files touched.** `build/src/utils/npm.js` (`extractNpmTarballAsync`, marked "anon-rpc-rs patch").

**Removal.** Delete the patch, its `patchedDependencies` entry, the `tar` override and this entry when the legacy example's `@expo/cli` no longer requires tar 7, or when a tar 7 release fixes the advisory.
