# @0xbow/anon-rpc-rs-react-native

Anonymized HTTP for React Native and Expo apps on iOS, Android, and web. `AnonRpcWorker` is the browser harness's [`AnonRpcWorker`](../../impl/browser-harness/) API, name for name, so viem and ethers code moves over unchanged. Start it with `AnonRpcWorker.tor()`, optionally await `ready`, `fetch`, pull logs with `acceptLog`, and `close()`. On iOS and Android, a native module calls the [Swift](../swift/) and [Kotlin](../kotlin/) SDKs, which send every request over a native Tor client inside the app. On web, the same import is the browser harness.

Worker bundles, which a specifier address names, run only in the browser harnesses, so on iOS and Android the package has no address or bundle constructor. On web, the browser harness runs them, as [Web](#web) describes.

## Requirements

The package has the following minimum versions:

| Platform | Minimum |
| --- | --- |
| React Native | 0.81 or later (peer range `>=0.81 <1`) |
| Expo (optional) | SDK 54, with a development build |
| iOS | 15.1, on devices and on arm64 and x86_64 simulators |
| Android | 7.0 (API 24), on `arm64-v8a`, `armeabi-v7a`, `x86`, and `x86_64` |

The module runs on the New Architecture as a TurboModule, and on the legacy architecture of React Native 0.81. Expo apps need a development build (`npx expo prebuild`) because Expo Go doesn't include the module. The repository's example apps cover both architectures: `example` uses Expo SDK 58 with React Native 0.88, and `example-legacy` uses Expo SDK 54 with React Native 0.81 and `newArchEnabled` set to `false`.

React Native 0.81's `fmt` pod doesn't compile as C++20 under Xcode 27. The config plugin [`example-legacy/fmt-cxx17.plugin.js`](example-legacy/fmt-cxx17.plugin.js) builds it as C++17.

## Setup

The package and the two harness packages it depends on are assets of this repository's GitHub releases. To download the package, the browser harness, and the harness core into the `vendor` directory, run the following command:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-react-native-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-browser-harness-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-harness-core-0.5.0-beta.1.tgz
```

Then depend on the package's tar file, and resolve its browser harness and harness core dependencies from their tar files with the override field your package manager reads. npm and Bun read `overrides`:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-react-native": "file:./vendor/0xbow-anon-rpc-rs-react-native-0.5.0-beta.1.tgz"
  },
  "overrides": {
    "@0xbow/anon-rpc-rs-browser-harness": "file:./vendor/0xbow-anon-rpc-rs-browser-harness-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-harness-core": "file:./vendor/0xbow-anon-rpc-rs-harness-core-0.5.0-beta.1.tgz"
  }
}
```

pnpm reads it under `pnpm.overrides`:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-react-native": "file:./vendor/0xbow-anon-rpc-rs-react-native-0.5.0-beta.1.tgz"
  },
  "pnpm": {
    "overrides": {
      "@0xbow/anon-rpc-rs-browser-harness": "file:./vendor/0xbow-anon-rpc-rs-browser-harness-0.5.0-beta.1.tgz",
      "@0xbow/anon-rpc-rs-harness-core": "file:./vendor/0xbow-anon-rpc-rs-harness-core-0.5.0-beta.1.tgz"
    }
  }
}
```

Yarn 4 reads it under `resolutions` and requires `nodeLinker: node-modules` in the `.yarnrc.yml` file:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-react-native": "file:./vendor/0xbow-anon-rpc-rs-react-native-0.5.0-beta.1.tgz"
  },
  "resolutions": {
    "@0xbow/anon-rpc-rs-browser-harness": "file:./vendor/0xbow-anon-rpc-rs-browser-harness-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-harness-core": "file:./vendor/0xbow-anon-rpc-rs-harness-core-0.5.0-beta.1.tgz"
  }
}
```

To finish the setup in an Expo app, do the following:

1. Add the package's config plugin to the `app.json` file: `"plugins": ["@0xbow/anon-rpc-rs-react-native"]`.
2. Run `npx expo prebuild`, then build the app.

The package bundles the Swift and Kotlin SDKs prebuilt, so you can build an app without a Rust toolchain, on EAS Build or on a local machine. On iOS, the config plugin adds the bundled `AnonRpc` pod to the Podfile. An app without Expo adds the following line to its Podfile:

```ruby
pod 'AnonRpc', :path => '../node_modules/@0xbow/anon-rpc-rs-react-native/native/ios'
```

The bundled `AnonRpc` pod carries the Swift SDK's privacy manifest in its `AnonRpcPrivacy.bundle`, so Xcode adds it to the app's privacy report.

On Android, the config plugin adds the bundled Maven repository, which holds `io.0xbow:anon-rpc-rs`, to the app's `build.gradle`, and the module adds it to every Gradle project of the app once Gradle configures the module. An app without Expo that builds with `--configure-on-demand` adds the following line to the `repositories` block of `allprojects` in `android/build.gradle`:

```groovy
maven { url "$rootDir/../node_modules/@0xbow/anon-rpc-rs-react-native/native/android" }
```

## Quick start

The following example starts a Tor worker and sends one JSON-RPC call through it:

```ts
import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-react-native";

// Bootstraps Tor in the background; fetches made before readiness wait for it.
const worker = AnonRpcWorker.tor();

// A standard fetch, routed over Tor.
const res = await worker.fetch("https://public-eth.nownodes.io", {
  method: "POST",
  headers: { "content-type": "application/json" },
  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_blockNumber", params: [] }),
});
const { result } = (await res.json()) as { result: string };
console.log(result);

worker.close();
```

On web, `AnonRpcWorker.tor()` takes the browser Tor worker's options, as [Web](#web) describes.

## Fetch

`fetch` takes the same arguments as the global `fetch` and is bound to its worker, so it works as a free function. React Native's `Response` has no streaming body, so `fetch` resolves after the whole body arrives, and the package buffers request bodies before sending them. `response.url` is the final URL after redirects. `https` URLs are verified inside your app against the Mozilla roots, so a Tor exit sees only ciphertext; `.onion` hosts work too. The following rules apply to requests and responses:

- Header fields pass through React Native's `Headers`, which keeps them in the order they were added and joins a repeated field's values with commas, `set-cookie` included.
- Aborting the request's `signal` cancels the native transfer.
- Any other member of `init` is a forwarded entry (SPEC §9.1), which crosses to the worker. Its value must be a plain value (§9.4: JSON, plus `undefined`, `Uint8Array` and `ArrayBuffer`), or the `fetch` rejects with a `TypeError`.
- A `tor()` worker reads `anonOptions.isolationKey` (§9.3) by [the crate's isolation rules](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#isolation). On the web, the Tor worker reads it too.

## Nym and Nox

On iOS and Android, `AnonRpcWorker.nym()` and `AnonRpcWorker.nox()` each start a worker over another network, with the same methods as a Tor worker:

```ts
const nym = AnonRpcWorker.nym();
const reduced = AnonRpcWorker.nym({ maxClients: 1, cover: "reduced" });
const nox = AnonRpcWorker.nox();
```

Nox is a demo network of 10 nodes that one team runs, so that team could link your calls to your IP address. Use it to try the network, not to protect anyone.

Both take `stateDir`, `cacheDir` and `maxClients`, and `nym` also takes `cover`. By default, each network keeps its state and cache in directories of its own, beside the Tor client's. A `start` takes the same options as `{ nym: {...} }` or `{ nox: {...} }`. On web, run the Nym and Nox bundles by their specifiers. [The crate's README](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#nym-and-nox) describes the options, the defaults, and how isolation and failures differ from Tor. A failed call carries its kind as `nymKind` or `noxKind` in the error's details, and `isTorExitFailure` is false for it.

## Testing without Tor

On iOS and Android, `AnonRpcWorker.direct()` is a worker that sends every request straight from the device, without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests` does. Use it in your own tests to run your code against local servers without bootstrapping Tor. Its `fetch` reaches loopback and private networks, and it anonymizes nothing, so keep it out of production code. A replacing worker or pool takes `{ direct: true }` as its `start`.

## Replacing workers and pools

`ReplacingWorker` is a `fetch` that starts a worker on first use and starts another when the worker in use stops answering. It replaces the worker because a route can stop carrying calls without the worker failing. `ready()` starts a worker without a call.

`WorkerPool` runs one replacing worker per isolation group and counts every live worker, spares included, against `maxWorkers`. `pool.group(key)` returns the group named `key`. When a group needs a worker and the budget is spent, the group waits, first come, first served. The least recently used group then gives up its worker after that worker's calls and response bodies finish, or at the call deadline. On iOS and Android, the anon-rpc crate runs both types through the Swift and Kotlin SDKs, by the rules of SPEC §5.1 and §5.2. Which traffic shares a group is the host's decision.

Both constructors take the following options:

| Option | Taken by | Description |
| --- | --- | --- |
| `start` | Both | How every worker starts: `{ tor: torConfig }`, `{ nym: nymConfig }`, `{ nox: noxConfig }` or `{ direct: true }`. On web, `{ tor }` or `{ specifier: workerInit }`. |
| `callTimeoutMs` | Both | How long a call can take after the worker is ready, to the end of its response body. A call with no response head by then fails with `timeout` and counts against the route; a body still open then errors with `timeout`. Without `callTimeoutMs`, a route that stops responding after the worker's first answer is never replaced. `pool.group(key, { callTimeoutMs })` sets it for one group, for example one that downloads large files. |
| `readyTimeoutMs` | Both | How long starting a worker and its `ready` together can take. A Tor, Nym or Nox worker whose bootstrap waits to retry at that point fails with `timeout` and a message that gives the bootstrap's last failure. The error carries that failure's `torKind`, `nymKind` or `noxKind`, such as `ClockSkew`, unless a `torKind` is one of an exit failure. |
| `maxWorkers` | `WorkerPool` | Required. The most workers alive at once, over every group and every spare. |
| `spare` | `WorkerPool` | How many started workers to keep for groups that have none. Default: `0`. |
| `idleCloseMs` | `WorkerPool` | How long a group's worker can go with no call pending before it closes. `pool.group(key, { idleCloseMs })` sets it for one group. |

Both types also supervise each call:

- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `isTorExitFailure(error)`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one might have arrived, so for a call that is not safe to repeat, set `redirect` to `manual` or `error` on the first attempt and on every resend.
- **Start failures.** A start that fails retires its worker, and the next call starts another.

A failure whose `torKind`, on the error or its `cause`, is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Errors, logs, and directories

Failures are `RpcError` objects. Each `code` is one of the specification's error codes, listed in `ErrorCode`, or a code that the worker reports for a failure. The error also carries the failure's details (SPEC §8) as properties of the `RpcError`, plain values keyed by name, such as `torKind` from a Tor worker.

`acceptLog({ signal })` returns the worker's log entries one at a time; an aborted call consumes no entry. Entries retained before `close()` stay readable after it.

`AnonRpcWorker.tor({ stateDir, cacheDir })` sets the directories the Tor client uses. By default, state lives in `anon-rpc/tor-state` in the app's data directory and the cache in `anon-rpc/tor-cache` in the app's cache directory. Workers in one process on the same pair of directories share one Tor client, which closes with the last of them, and each still builds its own circuits and connections. Each worker is a separate isolation group, so use one worker for each identity that must stay unlinkable.

## Web

On `react-native-web`, the package's `browser` entry re-exports `AnonRpcWorker` and `RpcError` from [`@0xbow/anon-rpc-rs-browser-harness`](../../impl/browser-harness/), which runs workers in a sandboxed iframe. The entry's `ReplacingWorker` and `WorkerPool` run the harness's workers and start each one as `start` says. On web, the package differs from iOS and Android in the following ways:

- `AnonRpcWorker.tor({ gateways, rpcProvider, expectedWorkerHash, iframeUrl })` runs the browser Tor worker, whose traffic leaves through the KPS `gateways`. `gateways` is required, `expectedWorkerHash` pins the bundle, and a `tor` start takes the same object.
- `new AnonRpcWorker({ address, preExisting: { rpcProvider } })` runs the worker bundle that a specifier address names, and a `{ specifier: workerInit }` start takes the same object.
- The harness's `AnonRpcWorker` has no `direct()`, and a `bundle` or `direct` start fails with `unsupported`.
- `iframeUrl` is honored.
- Response bodies stream.

## Build the bundled SDKs

In a checkout of this repository, build the bundled SDKs from source before you build the package or an example app:

```sh
npm --prefix packages/react-native run build:native
```

The iOS build needs Xcode and the Rust iOS targets, as [`packages/swift`](../swift/) describes. The Android build needs the Android NDK and the Rust Android targets, as [`packages/kotlin`](../kotlin/) describes. To limit the Android build to some ABIs, list them in `ANON_RPC_ABIS`, for example `ANON_RPC_ABIS=x86_64`.

## Tests

The following commands install the dependencies and run the package's tests:

```sh
bun install --cwd packages/react-native
npm --prefix packages/react-native/example install
npm --prefix packages/react-native test
```

`npm test` typechecks the package, runs its JavaScript tests over a fake native module, and checks that the example's Metro web resolution selects the web entry. That check needs the browser harness built (`npm --prefix impl/browser-harness run build`).

The `example` and `example-legacy` apps run the conformance cases through the real module on a simulator or emulator and report them to `check.mjs`. To run `example`, build the bundled SDKs, then run the following commands from the `packages/react-native/example` directory:

```sh
npx expo prebuild --clean --no-install
(cd ios && pod install && xcodebuild -workspace AnonRpcExample.xcworkspace -scheme AnonRpcExample -configuration Debug -sdk iphonesimulator -destination 'id=SIMULATOR_ID' -derivedDataPath build/DerivedData build)
node check.mjs ios ios/build/DerivedData/Build/Products/Debug-iphonesimulator/AnonRpcExample.app SIMULATOR_ID
(cd android && ./gradlew :app:assembleDebug)
node check.mjs android android/app/build/outputs/apk/debug/app-debug.apk EMULATOR_SERIAL
```

Replace the following:

- `SIMULATOR_ID`: the UDID of the iOS simulator.
- `EMULATOR_SERIAL`: the serial number of the Android emulator.

To run `example-legacy`, install it with `bun install --frozen-lockfile --cwd packages/react-native/example-legacy`, which applies its patch to Expo CLI, then run the same commands from its directory, with `node ../example/check.mjs` in place of `node check.mjs`.

The case that fetches over the live Tor network runs only with `ANON_RPC_LIVE=1` in the environment of `check.mjs`.
