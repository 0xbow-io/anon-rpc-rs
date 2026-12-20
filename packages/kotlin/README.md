# anon-rpc for Kotlin

Anonymized HTTP for Android applications. `AnonRpcWorker` gives Kotlin code the experience of the JavaScript `AnonRpcWorker` from the [anon-rpc specification](../../SPEC.md): construct it from a specifier address, optionally call `ready()`, fetch, pull logs, and `close()`. The worker runs the hash-pinned worker bundle in an embedded sandbox, or `AnonRpcWorker.tor(...)` sends every request over a native Tor client in your process. Both come from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through its C ABI.

The Android library module `anon-rpc` (Maven coordinates `io.0xbow:anon-rpc-rs`) has the following requirements:

- Android 6.0 (API 23) or later, on `arm64-v8a`, `armeabi-v7a`, `x86`, and `x86_64`.
- Kotlin 2.2: the library compiles with Kotlin 2.2 as its language and API version, and depends on `kotlin-stdlib` 2.2.21.
- JVM 17: the library compiles to JVM 17 bytecode.
- No minimum `compileSdk`: the library sets none for your app.
- OkHttp 4.12.0 and kotlinx-coroutines 1.10.2 or later: the library depends on these versions.

## Install

The library is an asset of this repository's GitHub releases, as a Maven repository that holds `io.0xbow:anon-rpc-rs` with its native libraries for all four ABIs. Download the library and extract it into `vendor/`:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/anon-rpc-rs-android-maven-0.4.0-beta.3.zip
unzip vendor/anon-rpc-rs-android-maven-0.4.0-beta.3.zip -d vendor
```

Add the directory to your build's repositories:

```kotlin
// settings.gradle.kts
dependencyResolutionManagement {
    repositories {
        google()
        mavenCentral()
        maven { url = uri("vendor/anon-rpc-rs-android-maven-0.4.0-beta.3") }
    }
}
```

Then depend on the library:

```kotlin
// app/build.gradle.kts
dependencies {
    implementation("io.0xbow:anon-rpc-rs:0.4.0-beta.3")
}
```

## Build the native libraries

In a checkout of this repository, Gradle builds the native libraries from this repository with [`cargo ndk`](https://github.com/bbqsrc/cargo-ndk). A build needs the following:

- The Rust toolchain that `rust-toolchain.toml` pins, with the Android targets: `rustup target add aarch64-linux-android armv7-linux-androideabi i686-linux-android x86_64-linux-android`.
- `cargo-ndk` at commit `ee7329a` or later, because NDK r30 rejects the target triple that cargo-ndk 4.1.2 passes to bindgen: `cargo install --locked --git https://github.com/bbqsrc/cargo-ndk --rev ee7329a390d29a8082e9ef01fdb6977a064b56d1 cargo-ndk`.
- JDK 17 or later.
- The Android SDK with NDK 30.0.16248370 and CMake 4.1.2.
- Gradle 9.8, to build the Gradle project in `packages/kotlin`.
- A C compiler, for unit tests on the host JVM, which build the host library instead.

To use the checkout, include the module in your build from its place in this repository:

```kotlin
// settings.gradle.kts
include(":anon-rpc")
project(":anon-rpc").projectDir = file("REPOSITORY_PATH/packages/kotlin/anon-rpc")
```

Replace `REPOSITORY_PATH` with the path to your checkout of this repository.

Your build needs the Android Gradle Plugin (AGP) 8.11 or later and the Gradle version that it requires. On AGP 8, and on AGP 9 with built-in Kotlin turned off, the module applies the Kotlin Android plugin from your build's classpath. Otherwise, the built-in Kotlin of AGP 9 compiles the module. This repository builds the module with AGP 9.4.1 and Kotlin 2.4.21.

The library's native code is about 9.9 MB for `arm64-v8a`, 7.8 MB for `armeabi-v7a`, 10.9 MB for `x86`, and 11.1 MB for `x86_64`. An app bundle delivers one ABI to each device.

## Quick start

The following example calls `eth_blockNumber` through a sandboxed worker:

```kotlin
val worker = AnonRpcWorker(
    context,
    // The anonymizing network's specifier contract, on mainnet.
    address = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
    // Reads the specifier contract once; any JSON-RPC endpoint works.
    rpcProvider = RpcProvider.url("https://ethereum-rpc.publicnode.com"),
)

// Optional: fetches made before readiness wait for it.
// worker.ready()

// A standard request, routed through the sandboxed worker.
val response = worker.fetch(
    AnonRpcRequest(
        url = "https://rpc.example/",
        method = "POST",
        headers = listOf("content-type" to "application/json"),
        body = AnonRpcRequest.Body.Bytes(
            """{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}""".toByteArray(),
        ),
    ),
)
println("${response.status} ${response.body.bytes().decodeToString()}")

worker.close() // fails anything still in flight with `closed`
```

The address in this example is the passthrough worker, which fulfills calls with an ordinary fetch: it exercises the sandbox and hash pinning without anonymizing anything. For Tor, construct `AnonRpcWorker.tor(TorConfig.default(context))` instead. The sandbox has no `WebAssembly`, so the tor-js worker does not run in it. Neither do the Nym and Nox workers, which need `WebAssembly` or a nested `Worker`: their `ready` fails, and nothing substitutes Tor for them.

`fetch` returns when the response headers arrive. The body is read once, as a `Flow<ByteArray>` with `asFlow()` or whole with `bytes()`; closing it before its end cancels the transfer. Canceling the calling coroutine cancels the fetch. `response.url` is the final URL after redirects. `https` URLs are verified inside your process against the Mozilla roots, so the Tor exit sees only ciphertext; `.onion` hosts work too.

A request body is bytes, which a redirect can resend, or a `Flow<ByteArray>`, which is sent as it is produced. A redirect other than 303 cannot resend a flow and fails with `unsupported`. To change the default redirect mode, `Redirect.FOLLOW`, pass `Redirect.MANUAL` or `Redirect.ERROR`. `AnonRpcRequest.fields` are forwarded entries (SPEC §9.1), which an embedded worker receives as members of its `requestInit`. A `tor` worker reads `anonOptions.isolationKey` (§9.3) by [the crate's isolation rules](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#isolation).

## Embedded workers

The address constructor reads the specifier's `workerHash()` and `workerResolvers()` through the `RpcProvider`, fetches the bundle from the first resolver that serves bytes with that hash, and runs only those bytes. The bundle constructor, `AnonRpcWorker(context, bundle)`, runs bundle bytes you already hold, identified by their keccak256 hash. The provider, `specifierChainId`, and `expectedWorkerHash` apply to the address constructor only. The constructors handle their options as follows:

- The specifier read and the bundle fetch are not anonymized. `RpcProvider.url(...)` posts JSON-RPC over the plain network through an HTTP client in the library. To read the contract another way, implement the `RpcProvider` function interface; the library calls it on a background thread, and it can block.
- `config` is an `AnonRpcValue`, a plain value (SPEC §9.4). It reaches the worker as `anonRpcWorker.config`. `Bytes` arrive as a `Uint8Array`, `ArrayBuffer` as an `ArrayBuffer`, `Undefined` as `undefined`, a `Number` exactly (`NaN`, the infinities and `-0` included), and a `Map` as a plain object in its order.
- Storage defaults to `anon-rpc/worker-storage` in the app's no-backup directory, one namespace per specifier address or bundle hash. The constructors that take `storageDir` place it elsewhere.
- The `fetch` that the worker calls refuses loopback and private networks unless `allowPrivateNetworks` is set.
- `specifierChainId` is the ID of the chain that the specifier contract is published on. When it is set, the worker asks the provider for `eth_chainId` before the specifier read, and `ready` fails with `protocol-error` on any other chain. It does not limit the chains the worker's fetches reach.
- `expectedWorkerHash` is the bundle hash the host requires, as `0x` and 64 hex digits. When it is set, the worker compares it with the specifier's `workerHash()` before fetching any bundle, and `ready` fails with `protocol-error` when they differ; a malformed value fails with `unsupported`.
- A failure the worker reports keeps its code in `AnonRpcException.workerCode`. The exception also carries the failure's details (SPEC §8) in `AnonRpcException.details`, plain values keyed by name, such as `torKind` from a Tor worker. Log arguments and messages that a worker writes can contain request content.

## OkHttp

`worker.okHttpClient()` returns an `OkHttpClient` whose interceptor sends every call through the worker. Calls follow redirects unless a request's `Redirect` tag, set with `Request.Builder.tag(Redirect::class.java, Redirect.MANUAL)`, says otherwise. OkHttp's redirect, retry, cookie, cache, and connection settings do not apply. A request body of unknown length or marked one-shot streams; any other is sent as bytes. `Call.cancel()` cancels the call, and closing a response body before its end cancels its transfer. Cancellation reaches the worker through the client's event listener, so a client derived with `newBuilder()` must not replace that listener.

## Replacing workers and pools

A worker's route can stop carrying calls without the worker failing. Two types start workers and replace them:

- `AnonRpcWorker.replacing(start, callTimeoutMillis, readyTimeoutMillis)` starts a worker as an `AnonRpcWorker.Start` describes (`Tor`, `Direct`, `Specifier`, or `Bundle`, with the options of the matching constructor) at the first call, and starts another when the route stops carrying calls.
- `WorkerPool(start, maxWorkers, spare, idleCloseMillis, callTimeoutMillis, readyTimeoutMillis)` runs one such worker per isolation group under a budget of live workers. `pool.group(key)` returns the group's worker, and `close()` on that worker closes the group and frees its place. A group that needs a worker when the budget is spent waits, first come, first served. The least recently used group gives up its worker after that worker's calls and response bodies are done, or at the call deadline.

Both types run in the Rust crate, which replaces a worker by the route-health rule of the specification's [§5.1](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#51-replacing-a-worker) and runs pools by [§5.2](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#52-worker-pools); their workers' `acceptLog` fails with `unsupported`. You decide which traffic shares a group.

Both types supervise each call:

- **Call deadline.** `callTimeoutMillis` runs from the worker being ready to the end of the response body. A call with no response head by then fails with `timeout`, and counts against the route if it has no `isolationKey`; a body still open then fails with `timeout`, and the worker stays.
- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `isTorExitFailure`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one may have arrived, so for a call that is not safe to repeat, set `redirect` to `manual` or `error` on the first attempt and on every resend.
- **Hash refusal.** When a start fails because the specifier pins a bundle other than `expectedWorkerHash`, no other worker starts. That call, every waiting call, and every later call and `ready` fail with the same error until `close()`. In a pool, it also fails later `group()` calls, later starts, and spare refills; a group whose worker is already running or starting keeps it. Other start failures still retire the worker and restart.

A failure whose `torKind` detail is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Errors, logs, and directories

Failures are `AnonRpcException` errors. `AnonRpcException` extends `IOException`, and its `code` is one of the specification's error codes, such as `ErrorCode.NETWORK_ERROR` or `ErrorCode.CLOSED`. Messages the library writes never contain request or response content.

`acceptLog()` returns the worker's log entries one at a time: bootstrap progress, readiness, failure, close, and the logs of an embedded worker. Up to 1,000 undelivered entries are kept.

`TorConfig.default(context)` keeps Tor state in the app's no-backup directory and its cache in the app's cache directory. Each worker runs its own Tor client; the first one on a pair of directories writes the state, and the others read it. Each worker is a separate isolation group, so use one worker for each identity that must stay unlinkable.

Blocking calls into the library run on dedicated threads, so they never block a coroutine dispatcher, and canceling a coroutine takes effect at once.

## Testing without Tor

`AnonRpcWorker.direct()` is a worker that sends every request straight from the device, without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests` does. Use it in your own tests to run your code against local servers without bootstrapping Tor. Its requests reach loopback and private networks, and it anonymizes nothing, so keep it out of production code. `AnonRpcWorker.Start.Direct` starts each worker of a replacing worker or a pool the same way.

## Tests

The first command runs the tests on the host JVM against local servers. The second runs the same local-server tests on a connected device or emulator, then tests against the live Tor network and mainnet:

```sh
gradle -p packages/kotlin :anon-rpc:testDebugUnitTest
gradle -p packages/kotlin :anon-rpc:connectedDebugAndroidTest
```

To build and test the module the way an app on AGP 8 does, pass `-PagpVersion=8.11.0` and run Gradle 8.14.
