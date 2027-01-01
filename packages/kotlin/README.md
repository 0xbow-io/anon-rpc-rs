# anon-rpc for Kotlin

Anonymized HTTP for Android applications. `AnonRpcWorker` gives Kotlin code the experience of the JavaScript `AnonRpcWorker` from the [anon-rpc specification](../../SPEC.md): start it with `AnonRpcWorker.tor(...)`, optionally call `ready()`, fetch, pull logs, and `close()`. The worker sends every request over a native Tor client in your process, or a native [Nym or Nox](#nym-and-nox) client, from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through its C ABI.

Worker bundles, which a specifier address names, run only in the browser harnesses, so this package has no address or bundle constructor.

The Android library module `anon-rpc` (Maven coordinates `io.0xbow:anon-rpc-rs`) has the following requirements:

- Android 6.0 (API 23) or later, on `arm64-v8a`, `armeabi-v7a`, `x86`, and `x86_64`.
- Kotlin 2.2: the library compiles with Kotlin 2.2 as its language and API version, and depends on `kotlin-stdlib` 2.2.21.
- JVM 17: the library compiles to JVM 17 bytecode.
- No minimum `compileSdk`: the library sets none for your app.
- kotlinx-coroutines 1.10.2 or later: the library depends on this version and on no other library besides `kotlin-stdlib`.

## Install

The library is an asset of this repository's GitHub releases, as a Maven repository that holds `io.0xbow:anon-rpc-rs` with its native libraries for all four ABIs, and the [OkHttp adapter](#okhttp) `io.0xbow:anon-rpc-rs-okhttp`. Download the library and extract it into `vendor/`:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/anon-rpc-rs-android-maven-0.5.0-beta.1.zip
unzip vendor/anon-rpc-rs-android-maven-0.5.0-beta.1.zip -d vendor
```

Add the directory to your build's repositories:

```kotlin
// settings.gradle.kts
dependencyResolutionManagement {
    repositories {
        google()
        mavenCentral()
        maven { url = uri("vendor/anon-rpc-rs-android-maven-0.5.0-beta.1") }
    }
}
```

Then depend on the library:

```kotlin
// app/build.gradle.kts
dependencies {
    implementation("io.0xbow:anon-rpc-rs:0.5.0-beta.1")
}
```

## Build the native libraries

In a checkout of this repository, Gradle builds the C ABI as a static library for each Android ABI with Cargo, and CMake links it into the JNI library with the NDK. A build needs the following:

- The Rust toolchain that `rust-toolchain.toml` pins, with the Android targets: `rustup target add aarch64-linux-android armv7-linux-androideabi i686-linux-android x86_64-linux-android`.
- JDK 17 or later.
- The Android SDK with NDK 30.0.16248370 and CMake 4.1.2.
- Gradle 9.8, to build the Gradle project in `packages/kotlin`.
- A C compiler, for unit tests on the host JVM, which build the host library instead.

To use the checkout, include the module in your build from its place in this repository, and the OkHttp adapter module if you use it:

```kotlin
// settings.gradle.kts
include(":anon-rpc", ":anon-rpc-okhttp")
project(":anon-rpc").projectDir = file("REPOSITORY_PATH/packages/kotlin/anon-rpc")
project(":anon-rpc-okhttp").projectDir = file("REPOSITORY_PATH/packages/kotlin/anon-rpc-okhttp")
```

Replace `REPOSITORY_PATH` with the path to your checkout of this repository.

Your build needs the Android Gradle Plugin (AGP) 8.11 or later and the Gradle version that it requires. On AGP 8, and on AGP 9 with built-in Kotlin turned off, the module applies the Kotlin Android plugin from your build's classpath. Otherwise, the built-in Kotlin of AGP 9 compiles the module. This repository builds the module with AGP 9.4.1 and Kotlin 2.4.21.

## Quick start

The following example calls `eth_blockNumber` over Tor:

```kotlin
// Bootstraps Tor in the background, with its directories under the app's.
val worker = AnonRpcWorker.tor(TorConfig.default(context))

// Optional: fetches made before readiness wait for it.
// worker.ready()

// A standard request, routed over Tor.
val response = worker.fetch(
    AnonRpcRequest(
        url = "https://public-eth.nownodes.io",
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

`fetch` returns when the response headers arrive. The body is read once, as a `Flow<ByteArray>` with `asFlow()` or whole with `bytes()`; closing it before its end cancels the transfer. Canceling the calling coroutine cancels the fetch. `response.url` is the final URL after redirects. `https` URLs are verified inside your process against the Mozilla roots, so the Tor exit sees only ciphertext; `.onion` hosts work too.

A request body is bytes, which a redirect can resend, or a `Flow<ByteArray>`, which is sent as it is produced. A redirect other than 303 cannot resend a flow and fails with `unsupported`. To change the default redirect mode, `Redirect.FOLLOW`, pass `Redirect.MANUAL` or `Redirect.ERROR`. `AnonRpcRequest.fields` are forwarded entries (SPEC §9.1). A `tor` worker reads `anonOptions.isolationKey` (§9.3) by [the crate's isolation rules](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#isolation).

## OkHttp

The Android library module `anon-rpc-okhttp` (Maven coordinates `io.0xbow:anon-rpc-rs-okhttp`) adapts a worker to OkHttp 4.12.0 and depends on that version. It is a separate artifact so that the core library depends on no HTTP library. Depend on it beside the core library:

```kotlin
// app/build.gradle.kts
dependencies {
    implementation("io.0xbow:anon-rpc-rs-okhttp:0.5.0-beta.1")
}
```

`worker.okHttpClient()`, imported from `anonrpc.okhttp`, returns an `OkHttpClient` whose interceptor sends every call through the worker's `fetch`. Calls follow redirects unless a request's `Redirect` tag, set with `Request.Builder.tag(Redirect::class.java, Redirect.MANUAL)`, says otherwise. OkHttp's redirect, retry, cookie, cache, and connection settings do not apply. A request body of unknown length or marked one-shot streams; any other is sent as bytes. `Call.cancel()` cancels the call, and closing a response body before its end cancels its transfer. Cancellation reaches the worker through the client's event listener, so a client derived with `newBuilder()` must not replace that listener.

## Replacing workers and pools

A worker's route can stop carrying calls without the worker failing. Two types start workers and replace them:

- `AnonRpcWorker.replacing(start, callTimeoutMillis, readyTimeoutMillis)` starts a worker as an `AnonRpcWorker.Start` describes (`Tor`, `Nym`, `Nox` or `Direct`, with the options of the matching constructor) at the first call, and starts another when the route stops carrying calls.
- `WorkerPool(start, maxWorkers, spare, idleCloseMillis, callTimeoutMillis, readyTimeoutMillis)` runs one such worker per isolation group under a budget of live workers. `pool.group(key)` returns the group's worker, and `close()` on that worker closes the group and frees its place. `pool.group(key, idleCloseMillis, callTimeoutMillis)` replaces the pool's values for one group, for example one that downloads large files. A group that needs a worker when the budget is spent waits, first come, first served. The least recently used group gives up its worker after that worker's calls and response bodies are done, or at the call deadline.

Both types run in the Rust crate, which replaces a worker by the route-health rule of the specification's [§5.1](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#51-replacing-a-worker) and runs pools by [§5.2](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md#52-worker-pools); their workers' `acceptLog` fails with `unsupported`. You decide which traffic shares a group.

Both types supervise each call:

- **Call deadline.** `callTimeoutMillis` runs from the worker being ready to the end of the response body. A call with no response head by then fails with `timeout`, and counts against the route if it has no `isolationKey`; a body still open then fails with `timeout`, and the worker stays.
- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `isTorExitFailure`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one might have arrived, so for a call that is not safe to repeat, set `redirect` to `Redirect.MANUAL` or `Redirect.ERROR` on the first attempt and on every resend.
- **Start failures.** A start that fails retires its worker, and the next call starts another.

A failure whose `torKind` detail is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Errors, logs, and directories

Failures are `AnonRpcException` errors. `AnonRpcException` extends `IOException`, and its `code` is one of the specification's error codes, such as `ErrorCode.NETWORK_ERROR` or `ErrorCode.CLOSED`. The exception also carries the failure's details (SPEC §8) in `AnonRpcException.details`, plain values keyed by name, such as `torKind` from a Tor worker. Messages the library writes never contain request or response content.

`acceptLog()` returns the worker's log entries one at a time: bootstrap progress, readiness, failure, and close. Up to 1,000 undelivered entries are kept.

`TorConfig.default(context)` keeps Tor state in the app's no-backup directory and its cache in the app's cache directory. Workers in one process on the same pair of directories share one Tor client, which closes with the last of them, and each still builds its own circuits and connections. Each worker is a separate isolation group, so use one worker for each identity that must stay unlinkable.

Canceling a coroutine takes effect at once. One thread at a time waits on the library's completion queue for every pending call and body read. When no thread waits, a `fetch`, `fetchBuffered` or body read on `Dispatchers.IO` waits on its caller's thread until its answer arrives. One on `Dispatchers.Default` waits there for at most 5 ms. An answer that arrives in that time reaches the caller without a thread hop. Every other wait goes to a daemon thread, `anon-rpc-completions`. New waits go to it as long as it runs. It ends once no wait is left. When the last wait to end was slow, it stays a second longer. A slow wait took more than 5 ms, or came from another dispatcher, such as the main thread's. So slow calls, such as those over Tor, share one thread and don't block a pool thread. Calls on other dispatchers never block them. A streamed upload writes from a thread of its own.

## Nym and Nox

`AnonRpcWorker.nym(...)` and `AnonRpcWorker.nox(...)` each start a worker over another network, with the same methods as a Tor worker:

```kotlin
val nym = AnonRpcWorker.nym(NymConfig.default(context))
val nox = AnonRpcWorker.nox(NoxConfig.default(context))
```

Nox is a demo network of 10 nodes that one team runs, so that team could link your calls to your IP address. Use it to try the network, not to protect anyone.

`NymConfig` and `NoxConfig` take `stateDir`, `cacheDir` and `maxClients`, and `NymConfig` also takes `cover`. By default, each network keeps its state and cache in directories of its own, beside the Tor client's. `AnonRpcWorker.Start` has `Nym` and `Nox` for replacing workers and pools. [The crate's README](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#nym-and-nox) describes the options, the defaults, and how isolation and failures differ from Tor. A failed call carries its kind as `nymKind` or `noxKind` in the error's details, and `isTorExitFailure` is false for it.

## Testing without Tor

`AnonRpcWorker.direct()` is a worker that sends every request straight from the device, without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests` does. Use it in your own tests to run your code against local servers without bootstrapping Tor. Its requests reach loopback and private networks, and it anonymizes nothing, so keep it out of production code. `AnonRpcWorker.Start.Direct` starts each worker of a replacing worker or a pool the same way.

## Tests

The first command runs the tests of the library and the OkHttp adapter on the host JVM against local servers. The second runs the same local-server tests on a connected device or emulator, then tests against the live Tor, Nym and Nox networks and mainnet:

```sh
gradle -p packages/kotlin :anon-rpc:testDebugUnitTest :anon-rpc-okhttp:testDebugUnitTest
gradle -p packages/kotlin :anon-rpc:connectedDebugAndroidTest :anon-rpc-okhttp:connectedDebugAndroidTest
```

To build and test the module the way an app on AGP 8 does, pass `-PagpVersion=8.11.0` and run Gradle 8.14.
