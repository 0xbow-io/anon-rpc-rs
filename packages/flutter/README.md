# anon_rpc_rs for Flutter

Anonymized HTTP for Flutter apps on iOS, Android, and macOS. `AnonRpcWorker` gives Dart code the experience of the JavaScript `AnonRpcWorker` from the [anon-rpc specification](../../SPEC.md): construct it from a specifier address, optionally await `ready`, fetch, pull logs, and `close()`. The worker runs the hash-pinned worker bundle in an embedded sandbox, or `AnonRpcWorker.tor()` sends every request over a native Tor client in your app. Both come from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through its C ABI.

The package requires Flutter 3.47.0 or later and Dart 3.13 or a later Dart 3 release. Its prebuilt libraries target the minimums of Flutter 3.47.8:

- iOS 15.0 or later, on devices and simulators.
- macOS 12.0 or later.
- Android API 24 or later, on `arm64-v8a`, `armeabi-v7a`, and `x86_64`.

## Install

The package is an asset of this repository's GitHub releases. Download the package and extract it into `vendor/`:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/anon-rpc-rs-flutter-0.4.0-beta.3.tar.gz
tar -xzf vendor/anon-rpc-rs-flutter-0.4.0-beta.3.tar.gz -C vendor
```

Then depend on it by path:

```yaml
dependencies:
  anon_rpc_rs:
    path: vendor/anon-rpc-rs-flutter-0.4.0-beta.3
```

## Build the native library

The package's build hook bundles the C ABI library for each target as a native asset. A release's package carries the libraries prebuilt in its `native` directory, one subdirectory per Rust target, so you can build an app that depends on it without a Rust toolchain.

In a checkout of this repository, the hook compiles the C ABI crate instead. A Flutter build then needs the Rust toolchain that `rust-toolchain.toml` pins, with the targets you build for. For Android, it also needs `cargo-ndk` at commit `ee7329a` or later, the first commit that builds with NDK r30. To add the targets and install `cargo-ndk`, run the following commands:

```sh
rustup target add aarch64-apple-ios aarch64-apple-ios-sim x86_64-apple-ios aarch64-apple-darwin x86_64-apple-darwin aarch64-linux-android armv7-linux-androideabi x86_64-linux-android
cargo install --locked --git https://github.com/bbqsrc/cargo-ndk --rev ee7329a390d29a8082e9ef01fdb6977a064b56d1 cargo-ndk
```

Android builds also need the NDK that Flutter's Android toolchain uses. To use the checkout, depend on `packages/flutter` as a path dependency.

## Quick start

The following example calls `eth_blockNumber` through a sandboxed worker:

```dart
import 'dart:convert';

import 'package:anon_rpc_rs/anon_rpc_rs.dart';

Future<String> blockNumber() async {
  final worker = AnonRpcWorker(
    // The anonymizing network's specifier contract, on mainnet.
    address: '0x4fd77be300f31c5fe6ab266d35d27750a3478d27',
    // Reads the specifier contract once; any JSON-RPC endpoint works.
    rpcProvider: RpcProvider.url(Uri.parse('https://ethereum-rpc.publicnode.com')),
  );

  // Optional: fetches made before readiness wait for it.
  // await worker.ready;

  // A package:http client, routed through the sandboxed worker.
  final response = await worker.client.post(
    Uri.parse('https://ethereum-rpc.publicnode.com'),
    headers: {'content-type': 'application/json'},
    body: '{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}',
  );

  worker.close(); // fails anything still in flight with `closed`
  return jsonDecode(response.body)['result'] as String;
}
```

The address in this example is the passthrough worker, which fulfills calls with an ordinary fetch: it exercises the sandbox and hash pinning without anonymizing anything. For Tor, construct `AnonRpcWorker.tor()` instead. The sandbox has no `WebAssembly`, so the tor-js worker does not run in it. Neither do the Nym and Nox workers, which need `WebAssembly` or a nested `Worker`: their `ready` fails, and nothing substitutes Tor for them.

## Fetch and `client`

`fetch(AnonRpcRequest, {abortTrigger})` completes when the response headers arrive, with an `AnonRpcResponse`. Its `body` is a `Stream<List<int>>` of chunks as they arrive, and its `url` is the final URL after redirects. Canceling the body's subscription cancels the transfer, and so does `abortTrigger` completing. `https` URLs are verified inside your app against the Mozilla roots, so a Tor exit sees only ciphertext; `.onion` hosts work too.

A request body is a `List<int>` or `String`, which a redirect can resend, or a `Stream<List<int>>`, which streams as the request reads it. A redirect other than 303 cannot resend a stream and fails with `ErrorCode.unsupported`. Redirects follow the Fetch standard; to change the default, set `redirect` to `Redirect.manual` or `Redirect.error`. `fields` are forwarded entries (SPEC §9.1), which an embedded worker receives as members of its `requestInit`. A `tor` worker reads `anonOptions.isolationKey` (§9.3) by [the crate's isolation rules](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#isolation).

`worker.client` is a `package:http` client over the worker, for code written against `http.Client`. It streams request bodies, honors the `abortTrigger` of an `AbortableRequest`, maps `followRedirects: false` to `Redirect.manual`, and wraps failures as `ClientException` (`RequestAbortedException` when `abortTrigger` completes). Closing it leaves the worker open.

## Embedded workers

`AnonRpcWorker(address:, rpcProvider:)` reads the specifier's `workerHash()` and `workerResolvers()` through the `RpcProvider`, fetches the bundle from the first resolver that serves bytes with that hash, and runs only those bytes. `AnonRpcWorker.bundle(bytes)` runs bundle bytes you already hold, identified by their keccak256 hash. The provider, `specifierChainId`, and `expectedWorkerHash` apply to the address constructor only. The constructors handle their options as follows:

- The specifier read and the bundle fetch are not anonymized. `RpcProvider.url(uri)` posts JSON-RPC over the plain network through an HTTP client in the library; `RpcProvider((method, params) async => ...)` reads the contract another way.
- `config` is a plain value (SPEC §9.4): null, `absent` (for `undefined`), a `bool`, a `num` (`NaN`, the infinities and `-0` included), a `String`, a `Uint8List`, a `ByteBuffer`, or a `List` or `Map<String, Object?>` of these. It reaches the worker as `anonRpcWorker.config`. A `Uint8List` arrives as a `Uint8Array`, a `ByteBuffer` as an `ArrayBuffer`, and a map as a plain object in its order. Leaving it out delivers `undefined`. Other values make the constructor throw an `AnonRpcException` with `ErrorCode.unsupported`.
- Storage defaults to `anon-rpc/worker-storage` in the app's data directory, one namespace per specifier address or bundle hash: the no-backup directory on Android, and `Library/Application Support` under the home directory on iOS and macOS, as in the Swift SDK (excluded from backup on iOS). To change it, pass `storageDirectory`.
- The `fetch` that the worker calls refuses loopback and private networks unless `allowPrivateNetworks` is set.
- `specifierChainId` is the ID of the chain that the specifier contract is published on. When it is set, the worker asks the provider for `eth_chainId` before the specifier read, and `ready` fails with `protocol-error` on any other chain. It does not limit the chains the worker's fetches reach.
- `expectedWorkerHash` is the bundle hash the host requires, as `0x` and 64 hex digits. When it is set, the worker compares it with the specifier's `workerHash()` before fetching any bundle, and `ready` fails with `protocol-error` when they differ; a malformed value fails with `unsupported`.

## Replacing workers and pools

A worker's route can stop carrying calls without the worker failing. Two types start workers and replace them:

- `AnonRpcWorker.replacing(start, callTimeout:, readyTimeout:)` starts a worker as an `AnonRpcWorkerStart` describes (`.tor`, `.direct`, `.specifier`, or `.bundle`, with the options of the matching constructor) at the first call, and starts another when the route stops carrying calls.
- `WorkerPool(start, maxWorkers:, spare:, idleClose:, callTimeout:, readyTimeout:)` runs one such worker per isolation group under a budget of live workers. `pool.group(key)` returns the group's worker, and `close()` on that worker closes the group and frees its place. A group that needs a worker when the budget is spent waits, first come, first served. The least recently used group gives up its worker after that worker's calls and response bodies are done, or at the call deadline.

Both types run in the Rust crate, which replaces a worker by the route-health rule of the specification's [§5.1](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#51-replacing-a-worker) and runs pools by [§5.2](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#52-worker-pools); their workers' `acceptLog` fails with `unsupported`. You decide which traffic shares a group.

Both types supervise each call:

- **Call deadline.** `callTimeout` runs from the worker being ready to the end of the response body. A call with no response head by then fails with `timeout`, and counts against the route if it has no `isolationKey`; a body still open then fails with `timeout`, and the worker stays.
- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `isTorExitFailure`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one may have arrived, so for a call that is not safe to repeat, set `redirect` to `manual` or `error` on the first attempt and on every resend.
- **Hash refusal.** When a start fails because the specifier pins a bundle other than `expectedWorkerHash`, no other worker starts. That call, every waiting call, and every later call and `ready` fail with the same error until `close()`. In a pool, it also fails later `group()` calls, later starts, and spare refills; a group whose worker is already running or starting keeps it. Other start failures still retire the worker and restart.

A failure whose `torKind` detail is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Errors, logs, and directories

Failures are `AnonRpcException` errors whose `code` is an `ErrorCode` from the specification, such as `ErrorCode.networkError` or `ErrorCode.closed`. A failure the worker reports keeps the worker's code in `workerCode`. The exception also carries the failure's details (SPEC §8) in `details`, plain values keyed by name, such as `torKind` from a Tor worker. Messages the library writes never contain request or response content. Log arguments and messages that a worker writes can contain request content.

`acceptLog()` returns the worker's log entries one at a time. Entries retained before `close()` stay readable after it; then `acceptLog()` fails with `ErrorCode.closed`. Up to 1,000 undelivered entries are kept.

`AnonRpcWorker.tor(stateDirectory:, cacheDirectory:)` sets the directories the Tor client uses. They default to `anon-rpc/tor-state` in the app's data directory and `anon-rpc/tor-cache` in the cache directory, the same directories as the Swift SDK on iOS and macOS. Workers with equal directories share one Tor client. Each worker is a separate isolation group, so use one worker for each identity that must stay unlinkable.

Blocking calls into the library run on separate isolates, so they never block the calling isolate.

## Testing without Tor

`AnonRpcWorker.direct()` is a worker that sends every request straight from the device, without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests` does. Use it in your own tests to run your code against local servers without bootstrapping Tor. Its requests reach loopback and private networks, and it anonymizes nothing, so keep it out of production code. `AnonRpcWorkerStart.direct()` starts each worker of a replacing worker or a pool the same way.

## Tests

The following command runs the hermetic checks against the macOS build of the library:

```sh
cd packages/flutter && flutter test
```

The example app runs the live checks against the Tor network and mainnet on a simulator or device. The repository doesn't commit its platform projects, so create them first:

```sh
cd packages/flutter/example
flutter create --platforms=ios,android .
flutter test integration_test -d DEVICE_ID
```

Replace `DEVICE_ID` with the ID of a simulator or device that `flutter devices` lists.
