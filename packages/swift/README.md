# AnonRpc for Swift

Anonymized HTTP for iOS and macOS applications. `AnonRpcWorker` gives Swift code the experience of the JavaScript `AnonRpcWorker` from the [anon-rpc specification](../../SPEC.md): start it with `AnonRpcWorker.tor()`, optionally await `ready()`, fetch, pull logs, and `close()`. The worker sends every request over a native Tor client in your process, or a native [Nym or Nox](#nym-and-nox) client, from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through its C ABI.

Worker bundles, which a specifier address names, run only in the browser harnesses, so this package has no address or bundle constructor.

The package requires iOS 15 or later or macOS 13 or later, and Swift 6.0 or later.

## Install

The package is an asset of this repository's GitHub releases, with its xcframework prebuilt. Download the package and extract it into `vendor/`:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/anon-rpc-rs-swift-0.5.0-beta.1.zip
unzip vendor/anon-rpc-rs-swift-0.5.0-beta.1.zip -d vendor
```

In Xcode, add `vendor/anon-rpc-rs-swift-0.5.0-beta.1` to your project as a local package and depend on the `AnonRpc` product. A `Package.swift` file depends on it as follows:

```swift
dependencies: [.package(path: "vendor/anon-rpc-rs-swift-0.5.0-beta.1")],
targets: [
    .executableTarget(name: "App", dependencies: [.product(name: "AnonRpc", package: "anon-rpc-rs-swift-0.5.0-beta.1")]),
]
```

## Build the native library

In a checkout of this repository, the package links `Artifacts/AnonRpcC.xcframework`, a static library that you build from this repository and that isn't committed. To build it, install Xcode and the Rust toolchain that `rust-toolchain.toml` pins, then add the Rust targets and run the build script:

```sh
rustup target add aarch64-apple-ios aarch64-apple-ios-sim x86_64-apple-ios aarch64-apple-darwin x86_64-apple-darwin
packages/swift/build-xcframework.sh
```

The framework holds an arm64 slice for iOS devices, and arm64 and x86_64 slices for the iOS simulator and macOS, so universal builds such as Release simulator builds and macOS archives link it.

To use the checkout, add `packages/swift` to your project as a local package and depend on the `AnonRpc` product.

## Privacy manifest

The package includes `PrivacyInfo.xcprivacy`, Apple's privacy manifest for the library, in its resource bundle: `AnonRpc_AnonRpc.bundle` from Swift Package Manager and `AnonRpcPrivacy.bundle` from CocoaPods. The manifest declares no tracking and no collected data. It declares one required-reason API, file timestamps (`stat` and `fstat`) with reason `C617.1`, because the library reads the size of its state and cache files in the directories the app gives it.

## Quick start

The following example calls `eth_blockNumber` over Tor:

```swift
import AnonRpc
import Foundation

// Bootstraps Tor in the background.
let worker = try AnonRpcWorker.tor()

// Optional: fetches made before readiness wait for it.
// try await worker.ready()

// A standard URLRequest, routed over Tor.
var request = URLRequest(url: URL(string: "https://public-eth.nownodes.io")!)
request.httpMethod = "POST"
request.setValue("application/json", forHTTPHeaderField: "content-type")
request.httpBody = Data(
    #"{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}"#.utf8)

let (data, response) = try await worker.data(for: request)
print(response.statusCode, String(decoding: data, as: UTF8.self))

worker.close()  // fails anything still in flight with `closed`
```

`data(for:)` returns the whole body. `bytes(for:)` returns when the response headers arrive, with an `AnonRpcWorker.Body` that yields `Data` chunks as they arrive. Canceling the task cancels the transfer, and so does releasing a body before its end. `https` URLs are verified inside your process against the Mozilla roots, so the Tor exit sees only ciphertext; `.onion` hosts work too.

## Foundation requests and responses

The worker reads a `URLRequest` as follows:

- Only the method, URL, headers, and body are sent. The cookie, cache, authentication, and timeout policies of `URLSession` do not apply.
- `URLRequest` holds its header fields in a dictionary, so they are sent in the order of their names, and a field set twice is sent once. To send fields in order with repeats kept apart, pass an `AnonRpcRequest` to `data(for:)` or `bytes(for:)` instead.
- An `httpBodyStream` is read once, as it is sent, so it cannot be sent again. A redirect other than 303 then fails with `unsupported`, and a 303 redirect, which drops the body, is followed.
- Redirects follow the Fetch standard. To change the default, `.follow`, pass `redirect: .manual` or `.error`.
- `AnonRpcRequest.fields` are forwarded entries (SPEC §9.1). A `tor()` worker reads `anonOptions.isolationKey` (§9.3) by [the crate's isolation rules](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#isolation).

The returned `AnonRpcWorker.HTTPResponse`, an `HTTPURLResponse`, has the final URL after redirects as its `url`. Its header dictionary combines repeated fields into one value separated by commas, as Foundation does; its `headerFieldList` keeps every field as the server sent it, in order.

## Replacing workers and pools

A worker's route can stop carrying calls without the worker failing. Two types start workers and replace them:

- `AnonRpcWorker.replacing(_:callTimeout:readyTimeout:)` starts a worker as an `AnonRpcWorker.Start` describes (`.tor`, `.nym`, `.nox` or `.direct`, with the options of the matching constructor) at the first call, and starts another when the route stops carrying calls.
- `WorkerPool(start:maxWorkers:spare:idleClose:callTimeout:readyTimeout:)` runs one such worker per isolation group under a budget of live workers. `pool.group(key)` returns the group's worker, and `close()` on that worker closes the group and frees its place. `pool.group(key, idleClose:callTimeout:)` replaces the pool's values for one group, for example one that downloads large files. A group that needs a worker when the budget is spent waits, first come, first served. The least recently used group gives up its worker after that worker's calls and response bodies are done, or at the call deadline.

Deadlines are in seconds. Both types run in the Rust crate, which replaces a worker by the route-health rule of the specification's [§5.1](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#51-replacing-a-worker) and runs pools by [§5.2](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#52-worker-pools); their workers' `acceptLog` fails with `unsupported`. You decide which traffic shares a group.

Both types supervise each call:

- **Call deadline.** `callTimeout` runs from the worker being ready to the end of the response body. A call with no response head by then fails with `timeout`, and counts against the route if it has no `isolationKey`; a body still open then fails with `timeout`, and the worker stays.
- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `isTorExitFailure`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one might have arrived, so for a call that is not safe to repeat, pass `redirect: .manual` or `.error` on the first attempt and on every resend.
- **Start failures.** A start that fails retires its worker, and the next call starts another.

A failure whose `torKind` detail is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Errors, logs, and directories

Failures are `AnonRpcError` values whose `code` is one of the specification's error codes, such as `.networkError` or `.closed`. The error also carries the failure's details (SPEC §8) in `AnonRpcError.details`, plain values keyed by name, such as `torKind` from a Tor worker. Messages the library writes never contain request or response content.

`acceptLog()` returns the worker's log entries one at a time: bootstrap progress, readiness, failure, and close. Up to 1,000 undelivered entries are kept.

`TorConfig` holds the directories the Tor client uses. By default, state lives in `Library/Application Support/anon-rpc/tor-state` and the cache in `Library/Caches/anon-rpc/tor-cache` under the home directory, which on iOS is the app's container. On iOS, each state directory a worker uses, a directory you pass included, is excluded from iCloud and device backups, so Tor guards stay on the device, as on Android; a directory that can't be created or excluded fails the worker with `permission-denied`. Workers in one process on the same pair of directories share one Tor client, which closes with the last of them, and each still builds its own circuits and connections. Each worker is a separate isolation group, so use one worker for each identity that must stay unlinkable.

Calls never block Swift's cooperative thread pool. One thread, `anon-rpc.completions`, waits on the library's completion queue for every pending call and body read, and ends a second after the last one finishes. A streamed upload writes from a thread of its own.

## Nym and Nox

`AnonRpcWorker.nym()` and `AnonRpcWorker.nox()` each start a worker over another network, with the same methods as a Tor worker:

```swift
let nym = try AnonRpcWorker.nym()
let reduced = try AnonRpcWorker.nym(config: NymConfig(maxClients: 1, cover: .reduced))
let nox = try AnonRpcWorker.nox()
```

Nox is a demo network of 10 nodes that one team runs, so that team could link your calls to your IP address. Use it to try the network, not to protect anyone.

`NymConfig` and `NoxConfig` take `stateDirectory`, `cacheDirectory` and `maxClients`, and `NymConfig` also takes `cover`. By default, each network keeps its state and cache in directories of its own, beside the Tor client's. `AnonRpcWorker.Start` has a `.nym` and a `.nox` case for replacing workers and pools. [The crate's README](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#nym-and-nox) describes the options, the defaults, and how isolation and failures differ from Tor. A failed call carries its kind as `nymKind` or `noxKind` in the error's details, and `isTorExitFailure` is false for it.

## Testing without Tor

`AnonRpcWorker.direct()` is a worker that sends every request straight from the device, without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests` does. Use it in your own tests to run your code against local servers without bootstrapping Tor. Its requests reach loopback and private networks, and it anonymizes nothing, so keep it out of production code. `AnonRpcWorker.Start.direct` starts each worker of a replacing worker or a pool the same way.

## Tests

The first command runs the local tests; the second adds the checks against the live Tor, Nym and Nox networks and mainnet:

```sh
swift test --package-path packages/swift
ANON_RPC_LIVE=1 swift test --package-path packages/swift
```

To run the tests with the live checks on the iOS simulator, run the following from `packages/swift`:

```sh
TEST_RUNNER_ANON_RPC_LIVE=1 xcodebuild test -scheme AnonRpc -destination 'platform=iOS Simulator,name=iPhone 17 Pro'
```
