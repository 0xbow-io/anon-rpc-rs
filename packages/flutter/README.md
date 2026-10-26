# anon_rpc_rs for Flutter

Anonymized HTTP for Flutter apps on iOS, Android, and macOS. `AnonRpcWorker` gives Dart code the experience of the JavaScript `AnonRpcWorker` from the [anon-rpc specification](../../SPEC.md): construct it from a specifier address, optionally await `ready`, fetch, pull logs, and `close()`. The worker runs the hash-pinned worker bundle in an embedded sandbox, or `AnonRpcWorker.tor()` sends every request over a native [Arti](https://gitlab.torproject.org/tpo/core/arti) Tor client in your app. Both come from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through its C ABI.

Requires Flutter 3.47 or later (Dart 3.13 or later).

## Install

The package is an asset of this repository's GitHub releases. The repository is private, so downloading it with [`gh`](https://cli.github.com/) needs an account with read access to it. Download and extract it into `vendor/`:

```sh
gh release download v0.4.0-alpha.6 --repo 0xbow-io/anon-rpc-rs --dir vendor --pattern 'anon-rpc-rs-flutter-0.4.0-alpha.6.tar.gz'
tar -xzf vendor/anon-rpc-rs-flutter-0.4.0-alpha.6.tar.gz -C vendor
```

Then depend on it by path:

```yaml
dependencies:
  anon_rpc_rs:
    path: vendor/anon-rpc-rs-flutter-0.4.0-alpha.6
```

## Build the native library

The package's build hook bundles the C ABI library for each target as a native asset. A release's package carries the library prebuilt in `native/<rust target>/` for iOS devices and simulators, macOS, and Android (`arm64-v8a`, `armeabi-v7a`, `x86_64`), built for the minimums of Flutter 3.47.5: iOS 15.0, macOS 12.0, and Android API 24. An app that depends on it needs no Rust toolchain.

In a checkout of this repository, the hook compiles the C ABI crate instead, so a Flutter build needs the Rust toolchain that `rust-toolchain.toml` pins, with the targets you build for:

```sh
rustup target add aarch64-apple-ios aarch64-apple-ios-sim aarch64-linux-android x86_64-linux-android
cargo install cargo-ndk
```

Android builds also need the NDK that Flutter's Android toolchain uses. Then depend on `packages/flutter` as a path dependency.

## Quick start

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

The address above is the passthrough worker, which fulfills calls with an ordinary fetch: it exercises the sandbox and hash pinning without anonymizing anything. For Tor, construct `AnonRpcWorker.tor()` instead; the sandbox has no `WebAssembly`, so the tor-js worker does not run here. Neither do the Nym and Nox workers, which need `WebAssembly` or a nested `Worker`: their `ready` fails, and nothing substitutes Tor for them.

## Fetch and `client`

`fetch(AnonRpcRequest, {abortTrigger})` completes once the response headers arrive, with an `AnonRpcResponse` whose `body` is a `Stream<List<int>>` of chunks as they arrive and whose `url` is the final URL after redirects. Cancelling the body's subscription cancels the transfer, and so does `abortTrigger` completing. `https` URLs are verified inside your app against the Mozilla roots, so a Tor exit sees only ciphertext; `.onion` hosts work too.

A request body is a `List<int>` or `String`, which a redirect can resend, or a `Stream<List<int>>`, which streams as the request reads it and which a redirect other than 303 cannot resend: that fails with `ErrorCode.unsupported`. Redirects follow the Fetch standard; set `redirect` to `Redirect.manual` or `Redirect.error` to change the default. `fields` are forwarded entries (SPEC §9.1), which an embedded worker receives as members of its `requestInit`; a `tor` worker reads `anonOptions.isolationKey` (§9.3), a string of 1 to 256 bytes, and calls with different keys never share a circuit or a connection.

`worker.client` is a `package:http` client over the worker, for code written against `http.Client`. It streams request bodies, honors an `AbortableRequest`'s `abortTrigger`, maps `followRedirects: false` to `Redirect.manual`, and wraps failures as `ClientException` (`RequestAbortedException` for an abort). Closing it leaves the worker open.

## Embedded workers

`AnonRpcWorker(address:, rpcProvider:)` reads the specifier's `workerHash()` and `workerResolvers()` through the `RpcProvider`, fetches the bundle from the first resolver that serves bytes with that hash, and runs only those bytes. `AnonRpcWorker.bundle(bytes)` runs bundle bytes you already hold, identified by their keccak256 hash.

- The specifier read and the bundle fetch are not anonymized. `RpcProvider.url(uri)` posts JSON-RPC over the plain network through the library's own HTTP client; `RpcProvider((method, params) async => ...)` reads the contract another way.
- `config` is a plain value (SPEC §9.4): null, `absent` (for `undefined`), a `bool`, a `num` (`NaN`, the infinities and `-0` included), a `String`, a `Uint8List`, a `ByteBuffer`, or a `List` or `Map<String, Object?>` of these, and reaches the worker as `anonRpcWorker.config`; a `Uint8List` arrives as a `Uint8Array`, a `ByteBuffer` as an `ArrayBuffer`, and a map as a plain object in its order. Leaving it out delivers `undefined`. Other values fail `ready` with `ErrorCode.unsupported`.
- Storage defaults to `anon-rpc/worker-storage` in the app's private data directory (the no-backup directory on Android; application support elsewhere, excluded from backup on iOS), one namespace per specifier address or bundle hash; pass `storageDirectory` to change it.
- The worker's own `fetch` refuses loopback and private networks unless `allowPrivateNetworks` is set.
- `specifierChainId` names the chain the specifier contract is published on. When it is set, the worker asks the provider for `eth_chainId` before the specifier read, and `ready` fails with `protocol-error` on any other chain. It does not limit the chains the worker's fetches reach.
- `expectedWorkerHash` is the bundle hash the host requires, as `0x` and 64 hex digits. When it is set, the worker compares it with the specifier's `workerHash()` before fetching any bundle, and `ready` fails with `protocol-error` when they differ; a malformed value fails with `unsupported`.

## Replacing workers and pools

A worker keeps the route it picks when it starts, and a route can carry nothing while the worker never fails. `AnonRpcWorker.replacing(start, callTimeout:, readyTimeout:)` starts a worker as an `AnonRpcWorkerStart` says (`.tor`, `.specifier` or `.bundle`, with the options of the matching constructor) at the first call, and starts a new one when the route stops carrying calls. `WorkerPool(start, maxWorkers:, spare:, idleClose:, callTimeout:, readyTimeout:)` runs one such worker per isolation group under a budget of live workers: `pool.group(key)` returns the group's worker, `close()` on it closes the group and frees its place, and a group that needs a worker when the budget is spent waits, first come first served, while the least recently used group gives up its worker once that worker's calls and response bodies are done, or at the call deadline. A worker is replaced when a call has failed or timed out with none answering since (the second such call, for a worker that has answered before), and either no call to another host is still waiting or the call timed out with no call to any host answering meanwhile. Both run in the Rust crate, by the rule of the specification's §5.1 and §5.2, and their workers' `acceptLog` fails with `unsupported`. Which traffic shares a group is yours to decide.

## Errors, logs, and directories

Failures are `AnonRpcException`s whose `code` is an `ErrorCode` from the specification, such as `ErrorCode.networkError` or `ErrorCode.closed`. A failure the worker reports keeps its own code in `workerCode`. Messages the library writes never contain request or response content; a worker's log arguments and messages are its own and may.

`acceptLog()` returns the worker's log entries one at a time. Entries retained before `close()` stay readable after it; then `acceptLog()` fails with `ErrorCode.closed`. Up to 1,000 undelivered entries are kept.

`AnonRpcWorker.tor(stateDirectory:, cacheDirectory:)` names the directories Arti uses, by default `anon-rpc/tor-state` in the app's private data directory and `anon-rpc/tor-cache` in the cache directory. Workers with equal directories share one Tor client; each worker is its own isolation group, so use one worker for each identity that must stay unlinkable.

Blocking calls into the library run on isolates of their own, never on the calling one.

## Tests

```sh
cd packages/flutter && flutter test
```

`flutter test` runs the hermetic checks against the macOS build of the library. The example app runs the live checks against the Tor network and mainnet on a simulator or device; its platform projects are generated, not committed:

```sh
cd packages/flutter/example
flutter create --platforms=ios,android .
flutter test integration_test -d <device>
```
