# Patched third-party code

This repository carries patched copies of the following third-party packages. Each entry names the upstream release and its checksum, why the patch exists, the files it touches, and when to remove it.

## @kpstreams/webrtc-client 0.2.1

`impl/browser-harness/src/host/kps-client/` holds `src/connection.ts`, `src/open-stream.ts` and `src/index.ts` from `kpstreams-webrtc-client-0.2.1.tgz` on npm (SHA-256 `c1fa6a30b79aa4ad1cd0703f24e7f86fbc6d61f420352af01b61adb6f76a7c80`), each under a header naming its origin, with the package's MIT `LICENSE` beside them. A `package.json` there names the package, so the harness's build lists it in `dist/THIRD-PARTY-LICENSES.md`. The harness bundles this copy into `dist/host.js` with the copy of `@kpstreams/core` below, so its consumers run the patched client and install no KPS package.

**Purpose.** Upstream `dial` checks its signal once on entry and registers its `abort` listener only after it sets up the offer and answer. A signal fires `abort` one time, so an `abort` event during that setup goes unseen: the dial keeps its `RTCPeerConnection` open until the handshake completes or fails (up to 15 s, or 11 s in Firefox), and a harness that closes a worker mid-download leaves that connection behind. A failure in that setup also leaves the peer connection open. The patch watches the signal from the moment the peer connection exists, races each setup step against it (a step in flight on a closed peer connection need never settle), checks it before the handshake wait, and closes the peer connection on any failure.

**Files touched.** `connection.ts` (`Connection.dial` and `#waitEstablished`, marked "anon-rpc-rs patch").

**Removal.** Delete the directory, this entry and its test (`impl/browser-harness/test/kps-client.test.ts`), and depend on `@kpstreams/webrtc-client` again, after a release handles an `abort` event during dial setup.

## @kpstreams/core 0.2.1

`impl/browser-harness/src/host/kps-core/` holds every file of `src/` from `kpstreams-core-0.2.1.tgz` on npm (integrity `sha512-cx82IpcAG2OoteTrUbHECIm2jc5rJ0+O8qB7cKAXdvkN5oje4aOIiF8nb7nEk+LSMISz8Zz7znrj+gzSXEBKuw==`), each under a header naming its origin, with the package's MIT `LICENSE` beside them. A `package.json` there names the package, so the harness's build lists it in `dist/THIRD-PARTY-LICENSES.md`. The harness bundles it into `dist/host.js`; the KPS client above imports it by relative path.

**Purpose.** The browser harness has no runtime dependency outside the repository. The copy is unchanged: the repository maintains it from here.

**Files touched.** None; each file gains only its origin header.

**Removal.** None planned. To take an upstream release, replace the directory's files with that release's `src/` and update the version here and in the directory's `package.json`.

## @kpstreams/server 0.2.1

`impl/third_party/kpstreams-server/` is `kpstreams-server-0.2.1.tgz` from npm (SHA-256 `6c4d06ea590950cd69866eca3a1441abf35cb62da72e610fcaa7e5bef79036a3`): its `dist/` JavaScript and type declarations without source maps, its `LICENSE` (MIT) and `README.md`, and a `package.json` made private, with its build scripts replaced by a test script. It installs its dependencies from its own `bun.lock`, outside the `impl` workspaces, so the release doesn't install them, and the tests that start KPS peers import it by path. Nothing here is published.

**Purpose.** Upstream has two defects that keep the end-to-end test off Firefox and off every OS except Linux:

- `listen` serves WebRTC behind a single-port relay that gives each client a separate loopback socket, and the WebRTC backend answers each binding request with that socket as the client's XOR-MAPPED-ADDRESS. Chromium accepts the answer; Firefox never completes the connection. The patched relay rewrites the address in each binding success response to the client's real one, and recomputes MESSAGE-INTEGRITY and FINGERPRINT. The integrity key is the backend's ICE password for the ufrag that the answered request named, matched by transaction ID and derived from the certhash.
- `listen` imports the QUIC backend, and with it `@infisical/quic`, whose native builds exist for Linux only. The patched `listen` loads the backend only when used, and takes `quic: "if-available"`, which serves WebRTC alone, on the public port, where `@infisical/quic` has no native build; any other failure to load QUIC still fails `listen`.

**Files touched.** `dist/stun-rewrite.js` and its declarations (added), `dist/demux.js`, `dist/demux.d.ts`, `dist/listener.js`, `dist/listener.d.ts`, `package.json`; `test/stun-rewrite.test.mjs` and `test/demux.test.mjs` (added). Each change is marked "anon-rpc-rs patch".

**Removal.** Delete the directory, this entry, the negation in `.gitignore` and its lockfile in the `LOCKFILES` list of `xtask/src/audit/osv.rs`. Then import `@kpstreams/server` from npm, installed outside the `impl` workspaces. Do so after a release reports each client's real address in binding responses and loads QUIC only when used.

## @expo/cli 54.0.28

`packages/react-native/example-legacy/patches/` holds a Bun patch to `@expo/cli` 54.0.28 from npm (integrity `sha512-lql0oETgps4OZaewYb11jYvTu7K30CyVZqggPUMRX4sQU7nrnFdOnDgpWIj2TWnZBWgau5MftjwANVgSjJHjrg==`), which the legacy example's `patchedDependencies` applies at install. The example is unpublished, and nothing published depends on this package.

**Purpose.** `@expo/cli` 54 requires tar 7, whose synchronous stream extraction never completes after an entry fails ([GHSA-25mm-r35j-6hgm](https://github.com/advisories/GHSA-25mm-r35j-6hgm)). Only tar 8 has the fix, and tar 8 replaces the stream that `extract()` returned with a promise. The example overrides tar to 8, and the patch passes the archive to `extract()` as its input.

**Files touched.** `build/src/utils/npm.js` (`extractNpmTarballAsync`, marked "anon-rpc-rs patch").

**Removal.** Delete the patch, its `patchedDependencies` entry, the `tar` override and this entry when the legacy example's `@expo/cli` no longer requires tar 7, or when a tar 7 release fixes the advisory.
