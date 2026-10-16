# @0xbow/anon-rpc-rs-browser-harness changelog

Changes to this package by version. Specification changes are in the
[specification changelog](../../CHANGELOG.md); this package implements the
spec version named in its README. Every first-party package shares the
workspace version.

## Unreleased

Implements spec 0.3.2 (unchanged).

- **Fixed: `close()` stops a boot in progress.** Closing a worker that was
  still reading its specifier, downloading its bundle, or waiting for its
  iframe used to reject `ready` and leave the boot running: a late resolver
  response went on to create the iframe and start the worker after the close,
  and a close during the iframe wait left the boot suspended. The boot now runs
  under the worker's lifetime: `close()` cancels the HTTP or KPS download in
  flight (the KPS dial keeps its 15-second deadline), skips the remaining
  specifier read and resolvers, and a provider, fetch or dial that completes
  after the close is ignored, with any stream it delivers closed.
- **Fixed: a fatal failure tears the worker down.** After `signalFailed()`, an
  uncaught worker error, or a failed boot, the iframe, the Web Worker inside
  it, the capability channel and the worker's KPS connections are released, as
  `close()` releases them. Previously the failed worker kept running until the
  host called `close()`. Retained log entries stay readable (§13.1).
- **Fixed: a call made just before a close or failure settles.** `fetch()`
  normalizes its request asynchronously; a close or failure in that gap used to
  leave the call pending forever. It now rejects with the failure.
- **Fixed: a worker's KPS dial without a signal times out again.** The kps
  client applies its 15-second dial deadline only when the caller passes no
  signal, and the bridge always passed one, so a worker dialling an
  unreachable peer without a signal of its own waited until the WebRTC
  handshake gave up. The bridge now restores the default for those dials; a
  worker that passes a signal still owns the deadline.
- **Fixed: the KPS bridge releases late connections.** A worker's `kps.dial`
  or `kps.openStream` still in flight when the worker is torn down is aborted,
  and one that completes anyway is closed instead of registered.
- **Fixed: worker bundles load on Firefox.** Firefox refuses
  `importScripts(blob:)` in a worker whose origin is opaque, which §6 makes
  the harness's worker, even for a blob the worker created itself and even
  when a CSP allows `blob:` (measured on Firefox 140 and 157). The worker
  runtime now probes with an empty blob script and, where that is refused,
  imports the verified bundle as a `data:` URL instead, with the same
  classic-script semantics. Other browsers keep using `blob:`. Probing first,
  rather than retrying after a failure, means a bundle whose top level throws
  is never run twice.
- **Integrators with a bootstrap page under a strict CSP** (`iframeUrl`): on
  Firefox, allow `data:` in that page's `script-src` wherever a policy applies
  there. Chromium needs no change.

Earlier releases are recorded in the git history.
