# @0xbow/anon-rpc-rs-browser-extension-harness

The browser extension harness gives a Manifest V3 (MV3) extension on Chromium
or Firefox an anonymized `fetch` through
[anon-rpc](https://github.com/ethereum/anon-rpc), a standard that lets a wallet
or application make anonymized RPC requests by running hash-pinned
anon-client code inside a sandboxed worker.

Implements the [anon-rpc specification](../../SPEC.md)
version **0.4.0**. The package version, without its pre-release suffix, is
at least the implemented specification version; a package release without a
specification change goes past it.

The package depends on and runs
[`@0xbow/anon-rpc-rs-browser-harness`](../browser-harness), which provides the
isolation, the §7 capability API, §8's call discipline, §9 payloads, §10's KPS
bridge, and §11 storage. This package adds the two things an extension changes
about *where* the harness runs: a DOM to hold the iframe (an offscreen document
on Chromium, the background page on Firefox) and a packaged page to load into
it. For the API the two packages share (known workers, the specifier chain
check, the expected bundle hash, per-call options, and logs), see the browser
harness README.

## Install

The package, the browser harness it depends on, and the harness core both depend on are assets of this repository's GitHub releases. Download all three into `vendor/`:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-browser-extension-harness-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-browser-harness-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-harness-core-0.5.0-beta.1.tgz
```

Then depend on the package's tar file, and resolve its browser harness and harness core dependencies from their tar files. Use the override field your package manager reads: `overrides` for npm and Bun, `pnpm.overrides` for pnpm, and `resolutions` for Yarn 4 (with `nodeLinker: node-modules` in `.yarnrc.yml`). For npm and Bun:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-browser-extension-harness": "file:./vendor/0xbow-anon-rpc-rs-browser-extension-harness-0.5.0-beta.1.tgz"
  },
  "overrides": {
    "@0xbow/anon-rpc-rs-browser-harness": "file:./vendor/0xbow-anon-rpc-rs-browser-harness-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-harness-core": "file:./vendor/0xbow-anon-rpc-rs-harness-core-0.5.0-beta.1.tgz"
  }
}
```

Copy the packaged assets into your extension as a step of your build script:

```sh
rm -rf extension/anon-rpc
cp -r node_modules/@0xbow/anon-rpc-rs-browser-extension-harness/dist/static/anon-rpc extension/
```

The copy creates `extension/anon-rpc/<version>-<hash>/` with four files:
`offscreen.html` and `offscreen.js` (the offscreen document), and
`sandbox.html` and `sandbox.js` (the §6 sandboxed page).

The copy belongs in your build because these files are one half of a protocol
whose other half is in `background.js`, which your bundler rebuilds from
`node_modules` on every install. An upgrade without a fresh copy pairs halves
that disagree *silently*: nothing on the boot path has a timeout, so
`worker.ready` never settles. The version stamp in the path turns a stale copy
into a missing file, and `ready` then fails with an error that gives the copy
command. The manifest entries stay the same across versions (see
[Manifest](#manifest)).

## Manifest

Every entry in the following manifest is required, and several fail without an
error that reports the cause:

```jsonc
{
  "manifest_version": 3,
  "background": { "service_worker": "background.js", "type": "module" },

  // The DOM the extension is allowed to have.
  "permissions": ["offscreen"],

  // For the offscreen document's fetch of the bundle. The worker gets none of
  // these permissions: it runs at a null origin, so its requests are ordinary
  // cross-origin requests subject to CORS.
  "host_permissions": ["https://your-resolver.example/*"],

  // Puts the worker's page at an opaque origin with a separate CSP, and is
  // what the remotely hosted code exception covers. This is the only CSP an
  // extension can relax, so §5's iframeUrl must point at a page listed here.
  "sandbox": { "pages": ["anon-rpc/*/sandbox.html"] },

  "content_security_policy": {
    "sandbox": "sandbox allow-scripts; script-src 'self' 'unsafe-inline' 'unsafe-eval' blob:; child-src 'self' blob:; worker-src 'self' blob:; connect-src *;"
  }
}
```

Some entries need explanation:

- **`blob:` in `script-src`.** The worker runtime and the worker bundle both
  load through `importScripts` from blob URLs, and `importScripts` is checked
  against `script-src` (`worker-src` doesn't apply). Without `blob:`, the
  bundle fails with `The script at 'blob:null/…' failed to load`, and the
  error doesn't mention CSP.
- **The `*` in `sandbox.pages`.** It matches as a wildcard, which keeps this
  entry stable across upgrades although the asset directory is
  version-stamped. [`probe/sandbox-glob.mjs`](probe/sandbox-glob.mjs) shows
  that a wildcard-listed page gets the sandbox CSP and that an unlisted one is
  refused `eval`.
- **`connect-src`.** It bounds what the worker can reach. `*` suits a general
  anon-client; if you know your worker's destinations, narrow it.
- **`iframeUrl` same-origin.** §6 requires the harness to reject a
  cross-origin `iframeUrl`, because one lets a third party choose what runs
  in the frame that contains the worker. Pass an extension-relative path; the
  harness resolves it against the extension's origin.

The manifest needs no `web_accessible_resources` entry, because an extension
page frames the sandboxed page. The e2e test passes with the entry removed.

A match pattern's host can't carry a port: `http://127.0.0.1:8545/*` is
invalid, and Chrome warns and drops the permission, after which every fetch
fails with a bare `Failed to fetch`. Use `http://127.0.0.1/*`, which matches
every port.

## Use

In the service worker, construct an `AnonRpcWorker` and call its `fetch`:

```ts
import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-browser-extension-harness";

const worker = new AnonRpcWorker({
  address: "0x…",                            // the §4 specifier contract
  preExisting: { rpcProvider: yourProvider }, // an RPC connection you already have
});

await worker.ready; // optional; you can call fetch immediately

const res = await worker.fetch("https://rpc.example", {
  method: "POST",
  headers: { "content-type": "application/json" },
  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_blockNumber", params: [] }),
});
```

`worker.fetch` is a standard `fetch` and is this-bound, so viem, ethers, or any
other library that takes a `fetch` can use it.

Construct the worker where you need it. A worker constructed once at install
time is lost when Chrome stops the idle service worker that holds it.
Constructing one is cheap, because the offscreen document reuses booted
workers; see
[Why an extension needs a separate harness](#why-an-extension-needs-a-separate-harness).

### Use an existing offscreen document

An extension can have only one offscreen document. If yours already has one,
call `mountOffscreenHost()` from it, and pass `offscreenUrl: false` so the
harness doesn't create another:

```ts
// in your existing offscreen document
import { mountOffscreenHost } from "@0xbow/anon-rpc-rs-browser-extension-harness/offscreen";
mountOffscreenHost();

// in the service worker
new AnonRpcWorker({ address, preExisting, offscreenUrl: false });
```

`mountOffscreenHost()` claims only ports named `anon-rpc.worker`, so it
coexists with whatever else that document does.

## Firefox

On Firefox, the MV3 background is an event page instead of a service worker,
and its document can hold the §6 iframe directly. `AnonRpcWorker` detects this
case (a DOM without the offscreen API) and runs the browser harness in place,
from the same import and with the same §5 API:

```ts
import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-browser-extension-harness";

const worker = new AnonRpcWorker({ address, preExisting: { rpcProvider } }); // Chrome or Firefox
```

The bundle contains both modes, because a service worker can't load code on
demand (`import()` is disallowed there). The in-page mode is the browser
harness, which the prebuilt `offscreen.js` also contains, so a Chromium build
carries it twice: about 18 KB minified and gzipped.

Copy only the assets each browser uses: `sandbox.html` and `sandbox.js` for
both, and `offscreen.html` and `offscreen.js` only for Chromium. A Firefox
build that copies the whole directory carries about 177 KB that it never
loads.

The Firefox manifest differs from Chrome's in three places:

```jsonc
{
  "manifest_version": 3,
  "background": { "page": "background.html" },          // an event page
  "host_permissions": ["https://your-resolver.example/*"],
  "sandbox": { "pages": ["anon-rpc/*/sandbox.html"] },
  "content_security_policy": {
    "sandbox": "sandbox allow-scripts; script-src 'self' blob: data: 'wasm-unsafe-eval'; worker-src blob:; connect-src *;"
  }
  // no "offscreen" permission
}
```

The manifest's isolation and policy work as follows:

- **The boundary is the `sandbox` attribute.** §6 requires the iframe to carry
  `sandbox="allow-scripts"`, and on Firefox that attribute isolates the
  worker: an opaque origin, with no extension APIs. Measured on Firefox 140
  and 157, Firefox applies no Content Security Policy inside an extension
  frame that carries the attribute: neither the extension's policy nor the
  manifest's `sandbox` policy, even for a page listed in `sandbox.pages`. That
  policy reaches the page only when it loads without the attribute, which §6
  rules out. Declare the page and the policy anyway, so the page stays
  protected wherever a policy applies. If Firefox applies the extension's
  policy there instead, it blocks the boot script and fails closed, which the
  e2e test catches.
- **`data:` in `script-src`.** Firefox refuses `importScripts(blob:)` in a
  worker whose origin is opaque, as §6 makes this one, even when a CSP allows
  `blob:`. The browser harness detects this and loads the bundle from a
  `data:` URL, with the same classic-script semantics. Chrome uses `blob:`, so
  only a Firefox manifest needs `data:`.
- **Firefox 140 (ESR) is the oldest version measured.** The policy shown is
  the narrowest one measured to work where a policy applies.
  `'wasm-unsafe-eval'` is for bundles that compile WebAssembly, as the Tor worker does.

Because the host is an event page, two behaviors change:

- **Lifetime.** Firefox suspends an event page 30 seconds after its last
  extension event, and the iframe and worker go with it. A worker's traffic
  doesn't count as activity, so while a worker boots, and while a call waits
  for its response, the harness makes an extension API call every 10 seconds,
  which does count. Measured on Firefox 155, a worker polled every 5 seconds
  kept the page loaded, and without the harness's calls the page was suspended
  at 30 seconds. A response body that is still streaming after its response
  arrived isn't covered, so read long downloads in a context that stays
  loaded. An idle worker still goes with the page, and the next use reads the
  specifier, fetches the bundle, and verifies it again. The offscreen document
  keeps booted workers, so the `reuse` option applies only on Chromium. §11
  storage is on the extension's origin and survives.
- **Every retry boots a worker.** `close()` tears the worker down, and the next
  `AnonRpcWorker` you construct boots another.

`example-firefox/` is a complete Firefox extension, and `test/e2e-firefox.mjs`
runs the same privilege-boundary checks against it as the Chromium e2e test.

## Why an extension needs a separate harness

§6 isolation is a Web Worker inside a null-origin sandboxed iframe, which
needs a DOM. Manifest V3 replaced the background page with a service worker,
which has no `document` to append an iframe to.

MV3 provides the offscreen document for this: an extension page with a DOM
that a service worker can create and message. The harness runs there, and the
service worker remotes to it:

```text
service worker       offscreen document   sandboxed page           Web Worker
──────────────       ──────────────────   ──────────────           ──────────
AnonRpcWorker (§5) ⟷ browser harness  →   opaque origin       →    the bundle
your wallet's code   §4 verify, §7-§11    anon-rpc/*/sandbox.html  (hash-pinned)
your RPC provider    the whole harness
      ↑                      │
      └──── provider calls ──┘
```

The iframe also needs a packaged page. The browser harness's default
`srcdoc` bootstrap never runs inside an extension: a `srcdoc` frame inherits
the embedder's Content Security Policy, MV3's policy is `script-src 'self'`,
and MV3 refuses to load an extension whose policy relaxes it. A page listed
in `sandbox.pages` gets a separate, writable CSP, so it is the only document an
extension can give the worker. `WorkerInit.iframeUrl` (SPEC §5) points the
harness at it. [`probe/csp.mjs`](probe/csp.mjs) and
[`probe/relax-csp.mjs`](probe/relax-csp.mjs) measure both halves.

Two more design choices follow from the extension platform:

**The offscreen document fetches and verifies the bundle**, and proxies §4's
provider calls out to the service worker. The reason is serialization.
Extension messaging serializes with JSON unless the extension opts in to
structured clone (`"message_serialization": "structured_clone"`, Chrome 148 or
later), and under JSON a `Uint8Array` doesn't throw: it arrives as
`{"0":72,"1":105}`. Request and response bodies are therefore base64 on the
wire, plain values cross in harness-core's tagged encoding, and the one large
binary payload stays off that wire. A provider call is a short JSON round
trip; a bundle is large.

**Booted workers outlive the service worker that asked for them.** Chrome stops
an idle service worker after about 30 seconds, and an `AnonRpcWorker` held in a
module variable goes with it. The offscreen document keeps booted workers, keyed
by address, `specifierChainId`, `expectedWorkerHash`, `iframeUrl`, and `config`,
and hands the same one back. A wakeup reuses a worker that already read the
specifier, fetched the bundle, and checked its hash, so a reconnect costs one
message. The e2e test asserts that a second call skips both the specifier read
and the bundle fetch. A worker stays booted for 10 minutes after its last
service worker disconnects. To change that, pass
`mountOffscreenHost({ idleMs })`, with `Infinity` to keep workers until the
offscreen document closes. To boot a separate worker instead of a cached one,
pass `reuse: false` to `AnonRpcWorker`.

## Remotely hosted code, and why this is allowed

Chrome Web Store policy prohibits remotely hosted code in MV3: all of an
extension's logic must be in its package. The harness fetches an anon-client
bundle at runtime, which is remotely hosted code.

The policy's exception covers this design: "remotely hosted code is supported
in sandboxed iframes"
([Chrome's migration guide](https://developer.chrome.com/docs/extensions/develop/migrate/improve-security)).
§6 isolation is a sandboxed iframe, so every conforming anon-rpc harness falls
inside the exception. The bundle is also hash-pinned onchain and verified
before it runs (§4), a stronger integrity claim than its presence in the zip
file, but the exception is the rule that applies. Check the current policy
before you publish.

**Firefox (AMO) has no such exception.** Its policy requires add-ons to be
self-contained and not load remote code for execution, with no exception for
sandboxed pages, and `addons-linter` flags `blob:` or `data:` in
`content_security_policy.sandbox` for manual review. Expect to explain the
design to a reviewer (the isolation and the onchain hash pin are the
argument), or include the bundle in the extension.

## What the worker can and cannot reach

The e2e test measures both sides of the privilege boundary in one run. The
offscreen document fetches a bundle from an endpoint that sends no CORS
headers, which works because it has host permissions, and then the worker
tries the same endpoint. The test reports the following:

```text
✓ the offscreen document fetched a bundle from a NO-CORS endpoint: it has host permissions
✓ worker code cannot reach the extension API (typeof chrome === "undefined")
✓ worker's own origin is "null", not chrome-extension://<id>
✓ worker CANNOT reach the same no-CORS endpoint: it has none of the extension's host permissions
```

An extension is a high-privilege place to run someone else's code (host
permissions, cookies, `chrome.*`), and none of that privilege reaches the
worker.

## Run the tests

To run the unit and e2e tests, run the following command:

```sh
npm test
```

The unit tests cover the wire codec, the body stream protocol, and both host
modes against a stub `chrome` API. Everything else is a browser-extension
mechanic that only a browser can test, so the e2e test assembles `example/`
into an unpacked extension and loads it into Chromium.

The e2e test needs the full Chromium build. Playwright's default headless
mode uses the separate `chromium-headless-shell` binary, which has no extension
support: an extension loaded into it is absent with no error, and the service
worker never appears. The test passes `channel: "chromium"` for this reason.
CI installs the browsers with
`npx playwright install --with-deps chromium firefox`.

`example/` is a complete, loadable extension. To load it, assemble it the way
`test/e2e.mjs` does, then open `chrome://extensions`, turn on **Developer
mode**, and click **Load unpacked**.

The Firefox e2e test (`test/e2e-firefox.mjs`) installs `example-firefox/` as a
temporary add-on through geckodriver, because Playwright's Firefox can't load
extensions. It skips itself unless `FIREFOX_BIN` and `GECKODRIVER` are set.
Firefox 140 is the oldest version measured.

## Differences from the browser harness

The browser harness runs inside this package, one document over, so this
package implements everything the browser harness does (§4 verification, §5,
§7, §8, §9, §10's KPS bridge, and §11 storage). This package adds the remoting
between the service worker and the offscreen document, which behaves as
follows:

- **Bodies stream in chunks the reader requests.** Extension messaging can't
  carry a `ReadableStream`, so on Chromium a §9 body crosses from the service
  worker to the offscreen document, or back, as base64 chunks and is rebuilt as
  a stream on the other side. The reading side requests each chunk, so a slow
  reader holds the worker back and chunks don't pile up in the service worker.
  Canceling or aborting stops both ends. Responses always stream. A request
  body streams when you pass a `ReadableStream`; any other body is already in
  memory and crosses whole. On Firefox the harness runs in the background
  page, so streams pass straight through.
- **A quiet stream can lose its service worker.** Chrome stops an idle
  extension service worker after about 30 seconds. Arriving chunks count as
  activity, but a response that goes silent for longer (a long poll, a
  subscription) can lose its service worker mid-body, which errors the stream.
  This case is unmeasured and has no workaround.
- **`config` and per-call options cross in a tagged encoding.** Extension
  messaging is JSON, so §9.4 plain values cross in harness-core's tagged
  encoding and arrive exactly, including `undefined`, `NaN`, `-0`, and bytes.
  In both modes, a value that is not plain throws a `TypeError` that gives its
  path: from the constructor for `config`, and from `fetch` for an `init`
  entry. §13 log arguments cross in the same encoding, so `acceptLog()`
  yields bytes as a `Uint8Array`; an argument that is not plain arrives as
  a string.

Two behaviors on Chromium are incomplete by design:

- **Bodies are always base64.** Chrome 148's opt-in structured clone lets a
  `Uint8Array` cross directly, but it depends on a manifest key the integrator
  sets and on the Chrome version. Base64 works in every case, so the harness
  uses it.
- **Errors cross as their name, message, and `code`.** A failed call also
  carries its error's §8 details, such as a Tor worker's `torKind`, so
  `isTorExitFailure(error)` works on it. A `SpecifierChainError` (with its
  chain IDs) and a `WorkerHashMismatchError` (with its hashes) are rebuilt as
  those classes. The service worker checks the address, `expectedWorkerHash`,
  `config`, and a `fetch` call's `init` entries itself, so those failures
  keep their `TypeError` class. Any other error, including a `TypeError`
  raised in the offscreen document, arrives as an `RpcError` with the original
  `name`. Branch on `name` or `code`, because `instanceof` doesn't match its
  original class.
