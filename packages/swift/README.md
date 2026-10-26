# AnonRpc for Swift

Anonymized HTTP for iOS and macOS applications. `AnonRpcWorker` gives Swift code the experience of the JavaScript `AnonRpcWorker` from the [anon-rpc specification](../../SPEC.md): construct it from a specifier address, optionally await `ready()`, fetch, pull logs, and `close()`. The worker runs the hash-pinned worker bundle in an embedded sandbox, or `AnonRpcWorker.tor()` sends every request over a native [Arti](https://gitlab.torproject.org/tpo/core/arti) Tor client in your process. Both come from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through its C ABI.

Supports iOS 15 and later and macOS 13 and later. Requires Swift 6.

## Install

The package is an asset of this repository's GitHub releases, with its xcframework prebuilt. The repository is private, so downloading it with [`gh`](https://cli.github.com/) needs an account with read access to it. Download and unzip it into `vendor/`:

```sh
gh release download v0.4.0-alpha.6 --repo 0xbow-io/anon-rpc-rs --dir vendor --pattern 'anon-rpc-rs-swift-0.4.0-alpha.6.zip'
unzip vendor/anon-rpc-rs-swift-0.4.0-alpha.6.zip -d vendor
```

Then add `vendor/anon-rpc-rs-swift-0.4.0-alpha.6` to your Xcode project as a local package and depend on the `AnonRpc` product, or depend on it from a `Package.swift`:

```swift
dependencies: [.package(path: "vendor/anon-rpc-rs-swift-0.4.0-alpha.6")],
targets: [
    .executableTarget(name: "App", dependencies: [.product(name: "AnonRpc", package: "anon-rpc-rs-swift-0.4.0-alpha.6")]),
]
```

## Build the native library

In a checkout of this repository, the package links `Artifacts/AnonRpcC.xcframework`, a static library built from this repository and not committed. Building it needs Xcode, the Rust toolchain that `rust-toolchain.toml` pins, and these Rust targets:

```sh
rustup target add aarch64-apple-ios aarch64-apple-ios-sim x86_64-apple-ios aarch64-apple-darwin x86_64-apple-darwin
packages/swift/build-xcframework.sh
```

The framework holds an arm64 slice for iOS devices, and arm64 and x86_64 slices for the iOS simulator and macOS, so universal builds such as Release simulator builds and macOS archives link it. Linked into an app, it adds about 8.5 MB to the iOS executable.

Then add `packages/swift` to your project as a local package and depend on the `AnonRpc` product.

## Quick start

```swift
import AnonRpc
import Foundation

let worker = try AnonRpcWorker(
    // The anonymizing network's specifier contract, on mainnet.
    address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
    // Reads the specifier contract once; any JSON-RPC endpoint works.
    rpcProvider: .url(URL(string: "https://ethereum-rpc.publicnode.com")!)
)

// Optional: fetches made before readiness wait for it.
// try await worker.ready()

// A standard URLRequest, routed through the sandboxed worker.
var request = URLRequest(url: URL(string: "https://rpc.example/")!)
request.httpMethod = "POST"
request.setValue("application/json", forHTTPHeaderField: "content-type")
request.httpBody = Data(
    #"{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}"#.utf8)

let (data, response) = try await worker.data(for: request)
print(response.statusCode, String(decoding: data, as: UTF8.self))

worker.close()  // fails anything still in flight with `closed`
```

The address above is the passthrough worker, which fulfills calls with an ordinary fetch: it exercises the sandbox and hash pinning without anonymizing anything. For Tor, construct `AnonRpcWorker.tor()` instead; the sandbox has no `WebAssembly`, so the tor-js worker does not run here. Neither do the Nym and Nox workers, which need `WebAssembly` or a nested `Worker`: their `ready` fails, and nothing substitutes Tor for them.

`data(for:)` returns the whole body. `bytes(for:)` returns once the response headers arrive, with an `AnonRpcWorker.Body` that yields `Data` chunks as they arrive. Cancelling the task cancels the transfer, and so does releasing a body before its end. `https` URLs are verified inside your process against the Mozilla roots, so the Tor exit sees only ciphertext; `.onion` hosts work too.

## Foundation requests and responses

`URLRequest` is the input format, not a `URLSession` configuration:

- Only the method, URL, headers, and body are sent. `URLSession`'s cookie, cache, authentication, and timeout policies do not apply.
- `URLRequest` holds its header fields in a dictionary, so they are sent in the order of their names, and a field set twice is sent once. To send fields in order with repeats kept apart, pass an `AnonRpcRequest` to `data(for:)` or `bytes(for:)` instead.
- An `httpBodyStream` is read once, as it is sent, so it cannot be sent again: a redirect other than 303 fails with `unsupported`, and a 303 redirect, which drops the body, is followed.
- Redirects follow the Fetch standard. Pass `redirect: .manual` or `.error` to change the default, `.follow`.
- `AnonRpcRequest.fields` are forwarded entries (SPEC §9.1): an embedded worker receives them as members of its `requestInit`. A `tor()` worker reads `anonOptions.isolationKey` (§9.3), a string of 1 to 256 bytes: calls with different keys never share a circuit or a connection.

The returned `AnonRpcWorker.HTTPResponse`, an `HTTPURLResponse`, has the final URL after redirects as its `url`. Its header dictionary combines repeated fields into one value separated by commas, as Foundation does; its `headerFieldList` keeps every field as the server sent it, in order.

## Embedded workers

`init(address:config:rpcProvider:specifierChainId:expectedWorkerHash:storageDirectory:allowPrivateNetworks:)` reads the specifier's `workerHash()` and `workerResolvers()` through the `RpcProvider`, fetches the bundle from the first resolver that serves bytes with that hash, and runs only those bytes. `init(bundle:...)` runs bundle bytes you already hold, identified by their keccak256 hash.

- The specifier read and the bundle fetch are not anonymized. `RpcProvider.url(_:)` posts JSON-RPC over the plain network through the library's own HTTP client; implement `RpcProvider` to read the contract another way.
- `config` is an `AnonRpcValue`, written as a literal: `["gateways": ["..."]]`. It reaches the worker as `anonRpcWorker.config`, a plain value (SPEC §9.4); `.bytes` arrive as a `Uint8Array`, `.arrayBuffer` as an `ArrayBuffer`, `.undefined` as `undefined`, a `.number` exactly (`NaN`, the infinities and `-0` included), and a map as a plain object in its order.
- Storage defaults to `Library/Application Support/anon-rpc/worker-storage`, one namespace per specifier address or bundle hash.
- The worker's own `fetch` refuses loopback and private networks unless `allowPrivateNetworks` is set.
- `specifierChainId` names the chain the specifier contract is published on. When it is set, the worker asks the provider for `eth_chainId` before the specifier read, and `ready` fails with `protocol-error` on any other chain. It does not limit the chains the worker's fetches reach.
- `expectedWorkerHash` is the bundle hash the host requires, as `0x` and 64 hex digits. When it is set, the worker compares it with the specifier's `workerHash()` before fetching any bundle, and `ready` fails with `protocol-error` when they differ; a malformed value fails with `unsupported`.
- A failure the worker reports keeps its code in `AnonRpcError.workerCode`. A worker's log arguments and messages are its own and may contain request content.

## Replacing workers and pools

A worker keeps the route it picks when it starts, and a route can carry nothing while the worker never fails. `AnonRpcWorker.replacing(_:callTimeout:readyTimeout:)` starts a worker as an `AnonRpcWorker.Start` says (`.tor`, `.specifier` or `.bundle`, with the options of the matching constructor) at the first call, and starts a new one when the route stops carrying calls. `WorkerPool(start:maxWorkers:spare:idleClose:callTimeout:readyTimeout:)` runs one such worker per isolation group under a budget of live workers: `pool.group(key)` returns the group's worker, `close()` on it closes the group and frees its place, and a group that needs a worker when the budget is spent waits, first come first served, while the least recently used group gives up its worker once that worker's calls and response bodies are done, or at the call deadline. Deadlines are in seconds. A worker is replaced when a call has failed or timed out with none answering since (the second such call, for a worker that has answered before), and either no call to another host is still waiting or the call timed out with no call to any host answering meanwhile. Both run in the Rust crate, by the rule of the specification's §5.1 and §5.2, and their workers' `acceptLog` fails with `unsupported`. Which traffic shares a group is yours to decide.

## Errors, logs, and directories

Failures are `AnonRpcError` values whose `code` is one of the specification's error codes, such as `.networkError` or `.closed`. Messages the library writes never contain request or response content.

`acceptLog()` returns the worker's log entries one at a time: bootstrap progress, readiness, failure, close, and an embedded worker's own logs. Up to 1,000 undelivered entries are kept.

`TorConfig` names the directories Arti uses. By default state lives in `Library/Application Support/anon-rpc/tor-state` and the cache in `Library/Caches/anon-rpc/tor-cache` under the home directory, which on iOS is the app's container. On iOS, `Library/Application Support/anon-rpc` is excluded from iCloud and device backups, so Tor guards and worker storage stay on the device, as on Android. Workers with equal directories share one Tor client; each worker is its own isolation group, so use one worker for each identity that must stay unlinkable.

Blocking calls into the library run on threads of their own, never on Swift's cooperative thread pool.

## Tests

```sh
swift test --package-path packages/swift
ANON_RPC_LIVE=1 swift test --package-path packages/swift
```

The second command adds the checks against the live Tor network and mainnet. On the iOS simulator, from `packages/swift`:

```sh
TEST_RUNNER_ANON_RPC_LIVE=1 xcodebuild test -scheme AnonRpc -destination 'platform=iOS Simulator,name=iPhone 17 Pro'
```
