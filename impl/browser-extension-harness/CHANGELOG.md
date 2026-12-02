# @0xbow/anon-rpc-rs-browser-extension-harness changelog

Changes to this package by version. Specification changes are in the
[specification changelog](../../CHANGELOG.md); this package implements the
spec version named in its README. Every first-party package shares the
workspace version, and this one pins `@0xbow/anon-rpc-rs-browser-harness`
to exactly that version.

## 0.4.0-beta.3 (2026-12-01)

- **Fixed: calls reach the worker in the order the host made them** (spec
  §8), in the offscreen mode too. A call with no body overtook an earlier
  one whose body was still being read.
- **Fixed: calls through Nym's worker 0.1.3 carry their request headers**,
  from `@0xbow/anon-rpc-rs-browser-harness` 0.4.0-beta.3, which this
  package pins.

## 0.4.0-beta.2 (2026-11-02)

- **Changed: every call carries one empty `user-agent` header** (spec
  §9.1), in place of any the host set, from
  `@0xbow/anon-rpc-rs-browser-harness` 0.4.0-beta.2, which this package
  pins.

## 0.4.0-beta.1 (2026-11-01)

- **Fixed: failures reject with `RpcError`**, as in the browser harness: a
  failed call, a failed boot, `close()`, and a call the offscreen document
  receives before it has booted, which now has code `closed`. `RpcError`
  is exported.
- **Fixed: in offscreen mode a call follows its `init.signal`.** An abort
  of a string or URL input's signal did not reach the call.
- **Changed: requests follow the browser harness's rules**, which this
  package now imports, so they are validated and encoded as there; in
  page mode, inherited `init` members are read as the `Request`
  constructor reads them.
- **Changed: in offscreen mode log arguments reach the service worker as
  plain values** (spec §13), bytes included, where each was a string. The
  service worker's console still describes bytes rather than printing
  them.
- **Fixed: a cached worker that fails while no service worker is attached
  is closed**, so the next boot starts a new one. It was served as ready
  and then failed. What it logged meanwhile reaches the next connection.
- The tor-js worker acts on `anonOptions.isolationKey`, and two workers on
  one storage namespace no longer overwrite each other's state, in the
  offscreen document too, as the
  [browser harness changelog](../browser-harness/CHANGELOG.md) describes.

## 0.4.0-alpha.8 (2026-10-26)

No changes to this package. It is released at the workspace version.

## 0.4.0-alpha.7 (2026-10-26)

Implements spec 0.4.0 (was 0.3.5). Requires
`@0xbow/anon-rpc-rs-browser-harness` and `@0xbow/anon-rpc-rs-harness-core`
at the same version (both pinned exactly).

- **Changed (breaking): per-call options replace worker-defined fields** (spec
  §9.1, §9.3). Every key of a `fetch` init that §9.1 does not model reaches
  the worker, in both modes: in-page through the browser harness, and over the
  hop from the service worker to the offscreen document in harness-core's
  tagged encoding, so `undefined`, `NaN`, `-0` and bytes arrive unchanged. A
  value that is not a §9.4 plain value rejects the `fetch` with a `TypeError`.
  An isolation key moves to `init.anonOptions.isolationKey`.
- **Changed (breaking): `config` must be a §9.4 plain value**: JSON, plus
  `undefined`, `Uint8Array` and `ArrayBuffer`. Anything else, or a cyclic
  value, makes the constructor throw a `TypeError` rather than fail `ready`.
  The offscreen worker cache keys on that exact value.
- `fetch` is typed `AnonFetch` (re-exported from the browser harness).
- **Added: streamed bodies on Chromium.** §9 bodies crossing from the service
  worker to the offscreen document used to be read whole first. They now cross
  as chunks that the reading side requests, and are rebuilt as streams.
  Responses always stream, so the first bytes are readable before the worker
  has finished and a large response is no longer held twice. A
  `ReadableStream` request body streams too (pass `duplex: "half"`, as `fetch`
  requires); other bodies cross whole as before. Canceling or aborting stops
  both ends.
- **Fixed: a `TypeError` from the offscreen document keeps its `code`,**
  so a malformed `expectedWorkerHash` fails with `unsupported` in both
  modes. Offscreen mode rebuilt the error with its message only.
- **Internal:** the log queue, the §9.4 plain-value encoding and the §12
  error helpers come from `@0xbow/anon-rpc-rs-harness-core`.

## 0.4.0-alpha.6 (2026-10-22)

Implements spec 0.3.5 (was 0.3.2).

- **Added: worker-defined fields** (spec 0.3.5, §9.3) in both modes, as
  browser harness 0.4.0-alpha.6 delivers them. A member of `fetch`'s `init`
  that the Fetch standard's `RequestInit` does not define reaches the worker
  as a member of its `requestInit` when its value is JSON or a `Uint8Array`.
  The background reads them when `fetch` is called, and any other value
  stays behind while the call is still sent.
- **Added: `WorkerInit.expectedWorkerHash`** in both modes, checked as
  browser harness 0.4.0-alpha.6 checks it. `ready` rejects with
  `WorkerHashMismatchError`, which this package re-exports and rebuilds in
  the service worker. A worker the background shares between callers is
  keyed by the expected hash too, so a caller never receives one booted
  without its check.
- **Changed: workers in one page share their boot reads, and the bundle is
  transferred into the sandbox instead of cloned,** by way of browser
  harness 0.4.0-alpha.6. The packaged `sandbox.js` is that release's
  `iframe-boot.js`.
- This package does not offer `ReplacingWorker` or `WorkerPool`, which the
  spec makes optional (§5.1, §5.2).

## 0.4.0-alpha.5 (2026-10-21)

Implements spec 0.3.2 (unchanged).

- **Fixed: a worker reads back its stored keys in a few round trips,** in
  both modes, by way of browser harness 0.4.0-alpha.5, whose storage reads
  ahead through a listing and shares IndexedDB transactions between
  operations. A tor-js worker starting on a stored directory spent 22 to
  37 s on Android Chrome reading it one key at a time, and now 1.7 to 5.1 s.

## 0.4.0-alpha.4 (2026-10-19)

Implements spec 0.3.2 (unchanged).

- **Changed: the GitHub release is marked Latest,** as for browser harness
  0.4.0-alpha.4. The package's behaviour is unchanged.

## 0.4.0-alpha.3 (2026-10-18)

Implements spec 0.3.2 (unchanged).

- **Fixed: request headers reach the destination through Nym,** in both
  modes, by way of browser harness 0.4.0-alpha.3. Nym's worker 0.1.0 dropped
  every request header, so endpoints that require `Content-Type` answered 415.
- **Fixed: tuple request headers are converted as fetch converts them,**
  by way of browser harness 0.4.0-alpha.3.

## 0.4.0-alpha.2 (2026-10-16)

Implements spec 0.3.2 (unchanged).

- **Added: `specifierChainId` reaches the browser harness** in both modes,
  and is part of the offscreen document's reuse key, so a worker booted
  without the chain check, or for another chain, is not handed back.
- **Fixed: `close()` during the extension's part of the boot.** Closing an
  `AnonRpcWorker` before its packaged-asset check finished went on to create
  the offscreen document and connect to it (Chromium), or to construct the
  in-page worker and read the specifier (Firefox). Neither happens now, and
  `ready` rejects with "worker closed".
- **Fixed: offscreen calls and failures that went unanswered.** A response
  whose body failed partway left the service worker's `fetch` pending forever;
  it now rejects with the failure. A worker that failed after `ready` stayed
  in the offscreen cache, so each new service worker was told `ready` and then
  failed every call; it is now evicted, and the connections using it are told.
  A service worker that went no longer takes one log entry with it.
- **Fixed: `config` reaches an offscreen worker intact.** It crossed extension
  messaging as JSON, which turned a `Uint8Array` into `{"0":…}` and dropped
  `undefined` properties and non-finite numbers without an error. These now
  cross tagged and arrive as they were, and a value JSON cannot carry (a
  `Date`, a `Map`, a class instance, a cycle) fails `ready` with a `TypeError`.
  An array hole arrives as `undefined`, and a shared value as two copies.
- **Fixed: offscreen log entries describe bytes at any depth.** Bytes inside
  an array or object crossed to the service worker as their contents; they now
  cross as `<n bytes>`, and a `BigInt` as its digits (§14).
- **Fixed: the offscreen mode handles requests and errors as the in-page mode
  does.** A `Request` input's `signal` and `redirect` are honoured, a stream
  body no longer throws, and headers the `Request` constructor drops (`Cookie`,
  `Origin`, …) reach the worker. A `TypeError` or `SpecifierChainError` from
  the offscreen document arrives as that class, `close()` fails calls with
  code `closed`, and a failed instance releases its port.
- **Fixed: Firefox no longer suspends the page under a working worker.**
  Firefox suspends an event page 30 seconds after its last extension event,
  and a worker's traffic is not one, so a boot or a run of calls that crossed
  the limit was cut off with the page. While a worker boots, and while a call
  waits for its response, the in-page mode now makes an extension API call
  every 10 seconds, which Firefox counts as activity. A response body still
  streaming afterwards, and an idle worker, still let the page go.
- **Fixed: `close()` in the extension page (Firefox) tears down before it
  returns.** Once the in-page worker existed, `close()` closed it a microtask
  later, so its iframe was still in the document when the call returned. It
  now closes the worker synchronously, as the browser harness does.
- **Added: `KNOWN_WORKERS`, `knownWorker`, `knownWorkerInit`, and
  `SpecifierChainError`** are re-exported from the browser harness, so an
  extension builds a published worker's init, chain check included, from
  this package alone.
- **Fixed: a POST caught by a close settles.** A request whose body was still
  being read when the worker closed or failed stayed pending forever; it now
  rejects with the failure.
- Picks up the browser harness's lifecycle fixes (cancelled boots, teardown on
  fatal failure) through its exact pin.
- **Added: Firefox support.** `AnonRpcWorker` now picks where the browser
  harness runs when it is constructed: in an offscreen document where
  `chrome.offscreen` exists (Chromium, as before), or directly in the
  extension page where there is a DOM (Firefox's MV3 background page, which
  has no offscreen documents and needs none). Same import, same init, same §5
  surface; existing Chromium integrations need no change.
- **Firefox manifest** (see the README's Firefox section): `background.page`,
  `sandbox.pages` plus a `content_security_policy.sandbox` with `data:` in
  `script-src`, and no `offscreen` permission. Measured on Firefox 140 ESR and
  157.
- **Firefox isolation model, documented.** The iframe's `sandbox` attribute is
  the boundary there: Firefox applies no CSP inside an extension frame
  carrying the attribute, even for a page listed in `sandbox.pages`. The page
  and policy are still declared for forward compatibility.
- **Firefox assets:** copy only `sandbox.html` and `sandbox.js`;
  `offscreen.html` and `offscreen.js` are Chromium-only.
- **Bundle size on Chromium:** both modes are now in the bundle, because a
  service worker cannot load code on demand (`import()` is disallowed there).
  The in-page mode is the browser harness itself, which the prebuilt
  `offscreen.js` also contains, so a Chromium service worker carries it twice,
  about 18 KB gzipped. Backgrounds under LavaMoat will see policy entries for
  `@0xbow/anon-rpc-rs-browser-harness` and `@kpstreams/*`, whose code only
  runs on Firefox.
- **AMO policy:** the README now notes that Firefox's add-on review has no
  exception for remotely hosted code in sandboxed pages, unlike the Chrome Web
  Store.
- **Tests:** a Firefox e2e (`test/e2e-firefox.mjs`) runs the Chromium e2e's
  privilege-boundary checks against a real Firefox through geckodriver;
  skipped unless `FIREFOX_BIN` and `GECKODRIVER` are set.

Earlier releases are recorded in the git history.
