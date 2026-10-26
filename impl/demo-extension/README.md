# anon-rpc demo extension

The site's balance-watcher demo, packaged as a Manifest V3 (MV3) browser
extension. It is the worked example for
[`@0xbow/anon-rpc-rs-browser-extension-harness`](../browser-extension-harness):
it carries out the install step that the package's README describes. The
[demo page](https://0xbow-io.github.io/anon-rpc-rs/demo/) offers it for
download as an archive.

The extension is a demo of the standard, so it isn't published to npm or to
any extension store.

To build and test the extension, run the following:

```sh
npm run build   # dist/unpacked/ and dist/anon-rpc-demo-extension.zip
npm test        # builds, loads dist/unpacked/ into Chromium, drives the popup, checks the .zip
```

To try it in Chrome, do the following:

1. Open `chrome://extensions`.
2. Turn on **Developer mode**.
3. Click **Load unpacked** and select `dist/unpacked`.

Chrome can't load a `.zip` file directly. The archive exists for the download
link; extract it before you load it.

## Extension contexts

An MV3 extension has three contexts, and the harness design needs all three:

| Context | Holds | Why it has to be there |
|---|---|---|
| `src/background.ts` | The `AnonRpcWorker`, the bootstrap RPC provider, and every anonymized call | A service worker is the only context that survives the popup closing |
| `src/popup.ts` | Only the UI and the poll timer | Chrome destroys a popup when it loses focus |
| The offscreen document | The harness, the null-origin sandbox, and the worker | A service worker has no DOM to put an iframe in |

A watcher in the popup ends when the popup closes. A worker tied to the
service worker's lifetime is re-verified each time Chrome wakes the extension.
The offscreen document outlives both, so the booted worker does too.

### Cold and warm boots

The popup's footer reports which kind of boot happened. The §4 specifier read
goes through the RPC provider in `background.ts`, so a call to that provider
marks a cold boot. The footer shows one of the following lines:

```text
cold boot in 88 ms: specifier read, bundle fetched, keccak256 verified
warm boot in 1 ms: reattached to the worker already running offscreen
```

The test checks both lines. It also checks that reopening the popup skips the
specifier read and the bundle fetch.

## Manifest

The `manifest.json` file carries `//`-prefixed keys that explain each entry.
The build strips them, because Chrome warns about unrecognized keys. For what
each entry does and which entries fail silently when wrong, see the
[browser extension harness's manifest notes](../browser-extension-harness/README.md#manifest).

Two entries are broader than a wallet needs:

- **`host_permissions: ["http://*/*", "https://*/*"]`**: the demo accepts any
  RPC endpoint and any specifier, so the offscreen document might need to
  fetch a bundle from any host. A wallet lists only the endpoints it uses.
  These permissions cover the offscreen document's *bundle* fetch and the
  service worker's bootstrap RPC call. Requests from the worker run at a null
  origin and are subject to CORS like a web page's.
- **`connect-src *`** in the sandbox CSP: the same reason applies.

## Archive

The `zip.mjs` file is a ZIP writer of under 100 lines on `node:zlib`. Apart
from bookkeeping, the format needs only `crc32` and `deflateRaw`, and Node
provides both. The writer uses a fixed timestamp and no extra fields, so the
same inputs produce byte-identical output. The site serves the archive, so a
stable archive keeps each deploy free of spurious diffs. The test asserts that
stability and validates the archive by parsing its central directory.
