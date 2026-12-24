# anon_rpc_rs for Flutter

Anonymized HTTP for Flutter apps on iOS, Android, and macOS. `AnonRpcWorker` gives Dart code the experience of the JavaScript `AnonRpcWorker` from the [anon-rpc specification](../../SPEC.md): start it with `AnonRpcWorker.tor()`, optionally await `ready`, fetch, pull logs, and `close()`. The worker sends every request over a native Tor client in your app, from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through its C ABI.

Worker bundles, which a specifier address names, run only in the browser lanes, such as the browser harness, so this package has no address or bundle constructor. The native bundle host can return if a network publishes a bundle that needs no WebAssembly.

The package requires Flutter 3.47.0 or later and Dart 3.13 or a later Dart 3 release. Its prebuilt libraries target the minimums of Flutter 3.47.8:

- iOS 15.0 or later, on devices and simulators.
- macOS 12.0 or later.
- Android API 24 or later, on `arm64-v8a`, `armeabi-v7a`, and `x86_64`.

## Install

The package is an asset of this repository's GitHub releases. Download the package and extract it into `vendor/`:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.4/anon-rpc-rs-flutter-0.4.0-beta.4.tar.gz
tar -xzf vendor/anon-rpc-rs-flutter-0.4.0-beta.4.tar.gz -C vendor
```

Then depend on it by path:

```yaml
dependencies:
  anon_rpc_rs:
    path: vendor/anon-rpc-rs-flutter-0.4.0-beta.4
```

## Build the native library

The package's build hook bundles the C ABI library for each target as a native asset. A release's package carries the libraries prebuilt in its `native` directory, one subdirectory per Rust target, so you can build an app that depends on it without a Rust toolchain.

In a checkout of this repository, the hook compiles the C ABI crate instead. A Flutter build then needs the Rust toolchain that `rust-toolchain.toml` pins, with the targets you build for. To add the targets, run the following command:

```sh
rustup target add aarch64-apple-ios aarch64-apple-ios-sim x86_64-apple-ios aarch64-apple-darwin x86_64-apple-darwin aarch64-linux-android armv7-linux-androideabi x86_64-linux-android
```

Android builds also need the NDK that Flutter's Android toolchain uses: the hook links each library with that NDK's clang wrapper for the target and the app's minimum API level. To use the checkout, depend on `packages/flutter` as a path dependency.

On iOS and macOS, the package is also a plugin whose pod, `darwin/anon_rpc_rs.podspec`, carries the library's privacy manifest in `anon_rpc_rs_privacy.bundle`. Flutter's native assets give the library's framework no place for one. The manifest is the Swift SDK's: no tracking, no collected data, and file timestamps with reason `C617.1`. The plugin has no Swift package, because Flutter names a plugin's package after its directory, and the package's directory isn't named `anon_rpc_rs`. A build that uses Swift Package Manager builds this plugin with CocoaPods and warns about it.

## Quick start

The following example calls `eth_blockNumber` over Tor:

```dart
import 'dart:convert';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';

Future<String> blockNumber() async {
  // Bootstraps Tor in the background.
  final worker = AnonRpcWorker.tor();

  // Optional: fetches made before readiness wait for it.
  // await worker.ready;

  // A standard request, routed over Tor.
  final response = await worker.fetch(
    AnonRpcRequest(
      Uri.parse('https://ethereum-rpc.publicnode.com'),
      method: 'POST',
      headers: [('content-type', 'application/json')],
      body: '{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}',
    ),
  );
  final body = await utf8.decodeStream(response.body);

  worker.close(); // fails anything still in flight with `closed`
  return jsonDecode(body)['result'] as String;
}
```

## Fetch

`fetch(AnonRpcRequest, {abortTrigger})` completes when the response headers arrive, with an `AnonRpcResponse`. Its `body` is a `Stream<List<int>>` of chunks as they arrive, and its `url` is the final URL after redirects. Canceling the body's subscription cancels the transfer, and so does `abortTrigger` completing. `https` URLs are verified inside your app against the Mozilla roots, so a Tor exit sees only ciphertext; `.onion` hosts work too.

A request body is a `List<int>` or `String`, which a redirect can resend, or a `Stream<List<int>>`, which streams as the request reads it. A redirect other than 303 cannot resend a stream and fails with `ErrorCode.unsupported`. Redirects follow the Fetch standard; to change the default, set `redirect` to `Redirect.manual` or `Redirect.error`. `fields` are forwarded entries (SPEC §9.1). A `tor` worker reads `anonOptions.isolationKey` (§9.3) by [the crate's isolation rules](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#isolation).

## package:http

The package [`anon_rpc_rs_http`](../flutter_http/) adapts a worker to `package:http`, for code written against `http.Client`. It is a separate package so that this one depends on no HTTP library. Its asset, `anon-rpc-rs-flutter-http-0.4.0-beta.4.tar.gz`, extracts beside this package's:

```yaml
dependencies:
  anon_rpc_rs:
    path: vendor/anon-rpc-rs-flutter-0.4.0-beta.4
  anon_rpc_rs_http:
    path: vendor/anon-rpc-rs-flutter-http-0.4.0-beta.4
```

With `package:anon_rpc_rs_http/anon_rpc_rs_http.dart` imported, `worker.client` is a `package:http` client over the worker. It streams request bodies, honors the `abortTrigger` of an `AbortableRequest`, maps `followRedirects: false` to `Redirect.manual`, and wraps failures as `ClientException` (`RequestAbortedException` when `abortTrigger` completes). A failure the worker reports is an `AnonRpcClientException`, which carries the `code`, `workerCode`, and `details` of the `AnonRpcException`. Closing the client leaves the worker open.

## Replacing workers and pools

A worker's route can stop carrying calls without the worker failing. Two types start workers and replace them:

- `AnonRpcWorker.replacing(start, callTimeout:, readyTimeout:)` starts a worker as an `AnonRpcWorkerStart` describes (`.tor` or `.direct`, with the options of the matching constructor) at the first call, and starts another when the route stops carrying calls.
- `WorkerPool(start, maxWorkers:, spare:, idleClose:, callTimeout:, readyTimeout:)` runs one such worker per isolation group under a budget of live workers. `pool.group(key)` returns the group's worker, and `close()` on that worker closes the group and frees its place. A group that needs a worker when the budget is spent waits, first come, first served. The least recently used group gives up its worker after that worker's calls and response bodies are done, or at the call deadline.

Both types run in the Rust crate, which replaces a worker by the route-health rule of the specification's [§5.1](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#51-replacing-a-worker) and runs pools by [§5.2](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#52-worker-pools); their workers' `acceptLog` fails with `unsupported`. You decide which traffic shares a group.

Both types supervise each call:

- **Call deadline.** `callTimeout` runs from the worker being ready to the end of the response body. A call with no response head by then fails with `timeout`, and counts against the route if it has no `isolationKey`; a body still open then fails with `timeout`, and the worker stays.
- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `isTorExitFailure`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one may have arrived, so for a call that is not safe to repeat, set `redirect` to `Redirect.manual` or `Redirect.error` on the first attempt and on every resend.
- **Start failures.** A start that fails retires its worker, and the next call starts another.

A failure whose `torKind` detail is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Errors, logs, and directories

Failures are `AnonRpcException` errors whose `code` is an `ErrorCode` from the specification, such as `ErrorCode.networkError` or `ErrorCode.closed`. The exception also carries the failure's details (SPEC §8) in `details`, plain values keyed by name, such as `torKind` from a Tor worker. Messages the library writes never contain request or response content.

`acceptLog()` returns the worker's log entries one at a time. Entries retained before `close()` stay readable after it; then `acceptLog()` fails with `ErrorCode.closed`. Up to 1,000 undelivered entries are kept.

`AnonRpcWorker.tor(stateDirectory:, cacheDirectory:)` sets the directories the Tor client uses. They default to `anon-rpc/tor-state` in the app's data directory and `anon-rpc/tor-cache` in the cache directory, the same directories as the Swift SDK on iOS and macOS. Workers in one process on the same pair of directories share one Tor client, which closes with the last of them, and each still builds its own circuits and connections. Each worker is a separate isolation group, so use one worker for each identity that must stay unlinkable.

Calls never block the calling isolate. One helper isolate waits on the library's completion queue for every pending call and body read, and ends a second after the last one finishes. A streamed upload writes from an isolate of its own.

## Testing without Tor

`AnonRpcWorker.direct()` is a worker that sends every request straight from the device, without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests` does. Use it in your own tests to run your code against local servers without bootstrapping Tor. Its requests reach loopback and private networks, and it anonymizes nothing, so keep it out of production code. `AnonRpcWorkerStart.direct()` starts each worker of a replacing worker or a pool the same way.

## Tests

The following commands run the hermetic checks of this package and of `anon_rpc_rs_http` against the macOS build of the library:

```sh
(cd packages/flutter && flutter test)
(cd packages/flutter_http && flutter test)
```

The example app runs the live checks of both packages against the Tor network and mainnet on a simulator or device. The repository doesn't commit its platform projects, so create them first:

```sh
cd packages/flutter/example
flutter create --platforms=ios,android .
flutter test integration_test -d DEVICE_ID
```

Replace `DEVICE_ID` with the ID of a simulator or device that `flutter devices` lists.
