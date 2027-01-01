# @0xbow/anon-rpc-rs-node

Anonymized HTTP for Node applications. `AnonRpcWorker` follows the browser harness's [`AnonRpcWorker`](../../impl/browser-harness/) API, name for name, so viem and ethers code moves over unchanged. Start it with `AnonRpcWorker.tor()`, optionally await `ready`, `fetch`, pull logs with `acceptLog`, and `close()`. The worker sends every request over a native Tor client inside your process, or a native [Nym or Nox](#nym-and-nox) client, which comes from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through a Node-API add-on.

Worker bundles, which a specifier address names, run only in the browser harnesses, so this package has no address or bundle constructor.

## Requirements

The package requires Node 22.13 or later. Each supported platform has a platform package that holds the prebuilt add-on, so you can install the package without a Rust toolchain. The supported platforms are the following:

| Operating system | Architectures | Platform packages |
| --- | --- | --- |
| macOS | Apple silicon, Intel | `darwin-arm64`, `darwin-x64` |
| Linux with glibc 2.28 or later | x64, arm64 | `linux-x64-gnu`, `linux-arm64-gnu` |
| Windows | x64 | `win32-x64-msvc` |

On any other platform, including Linux with musl, importing the package throws an `Error` that names the platform.

## Install

The package and its platform packages are assets of this repository's GitHub releases. To download the package and all five platform packages into the `vendor` directory, run the following command:

```sh
curl -fL --create-dirs --output-dir vendor --remote-name-all \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-node-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-node-darwin-arm64-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-node-darwin-x64-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.5.0-beta.1.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.5.0-beta.1/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.5.0-beta.1.tgz
```

Then depend on the package's tar file, and resolve every platform package from its tar file with the override field your package manager reads. The package lists all five platform packages as optional dependencies, so the package manager looks up any platform package left out of the overrides on the npm registry. npm and Bun read `overrides`:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-node": "file:./vendor/0xbow-anon-rpc-rs-node-0.5.0-beta.1.tgz"
  },
  "overrides": {
    "@0xbow/anon-rpc-rs-node-darwin-arm64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-arm64-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-node-darwin-x64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-x64-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-node-linux-x64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-node-linux-arm64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "file:./vendor/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.5.0-beta.1.tgz"
  }
}
```

pnpm reads the same map under `pnpm.overrides`:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-node": "file:./vendor/0xbow-anon-rpc-rs-node-0.5.0-beta.1.tgz"
  },
  "pnpm": {
    "overrides": {
      "@0xbow/anon-rpc-rs-node-darwin-arm64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-arm64-0.5.0-beta.1.tgz",
      "@0xbow/anon-rpc-rs-node-darwin-x64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-x64-0.5.0-beta.1.tgz",
      "@0xbow/anon-rpc-rs-node-linux-x64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.5.0-beta.1.tgz",
      "@0xbow/anon-rpc-rs-node-linux-arm64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.5.0-beta.1.tgz",
      "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "file:./vendor/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.5.0-beta.1.tgz"
    }
  }
}
```

Yarn 4 reads the map under `resolutions` and requires `nodeLinker: node-modules` in the `.yarnrc.yml` file:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-node": "file:./vendor/0xbow-anon-rpc-rs-node-0.5.0-beta.1.tgz"
  },
  "resolutions": {
    "@0xbow/anon-rpc-rs-node-darwin-arm64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-arm64-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-node-darwin-x64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-x64-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-node-linux-x64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-node-linux-arm64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.5.0-beta.1.tgz",
    "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "file:./vendor/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.5.0-beta.1.tgz"
  }
}
```

## Quick start

The following example starts a Tor worker and sends one JSON-RPC call through it:

```ts
import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-node";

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

To use the worker with viem, pass its `fetch` to the `http` transport:

```ts
import { createPublicClient, http } from "viem";
import { mainnet } from "viem/chains";

const client = createPublicClient({
  chain: mainnet,
  transport: http("https://public-eth.nownodes.io", { fetchFn: worker.fetch }),
});
```

## Fetch

`fetch` takes the same arguments as the global `fetch` and is bound to its worker, so it works as a free function. It resolves when the response headers arrive, with a `Response` whose body is a `ReadableStream` that yields chunks as they arrive. `response.url` is the final URL after redirects. `https` URLs are verified inside your process against the Mozilla roots, so a Tor exit sees only ciphertext; `.onion` hosts work too. The following rules apply to requests and responses:

- A request body that is a `ReadableStream`, or the body of a `Request` passed as the input, streams as the request reads it. It can't be sent twice, so a redirect other than 303 fails with `unsupported`. The package buffers other bodies, which a redirect can resend.
- Aborting the request's `signal`, canceling the response body or its reader, or calling `close()` cancels the native transfer. A response keeps its worker open while the response is reachable, so dropping the worker doesn't fail a body that is still being read. A response abandoned without being read or canceled holds its transfer and its worker until it is garbage collected.
- `fetch` uses the method, URL, headers, body, redirect mode, and signal. Cookie, cache, credential, and mode options don't apply.
- Any other member of `init` is a forwarded entry (SPEC §9.1), which crosses to the worker. Its value is copied when `fetch` is called and must be a plain value (§9.4: JSON, plus `undefined`, `Uint8Array` and `ArrayBuffer`), or the `fetch` rejects with a `TypeError`. A `tor()` worker reads `anonOptions.isolationKey` (§9.3) by [the crate's isolation rules](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#isolation).

## Errors, logs, and directories

Failures are `RpcError` objects. Each `code` is one of the specification's error codes, listed in `ErrorCode`. The error also carries the failure's details (SPEC §8) as properties of the `RpcError`, plain values keyed by name, such as `torKind` from a Tor worker. Messages that the library writes never contain request or response content.

`acceptLog({ signal })` returns the worker's log entries one at a time; an aborted call consumes no entry. A worker retains up to 1,000 undelivered entries and drops the oldest after that. Entries retained before `close()` stay readable after it.

`AnonRpcWorker.tor({ stateDir, cacheDir })` sets the directories the Tor client uses. By default, state lives in `anon-rpc/tor-state` in the platform's local data directory and the cache in `anon-rpc/tor-cache` in the platform's cache directory. Workers in one process on the same pair of directories share one Tor client, which closes with the last of them, and each still builds its own circuits and connections. Each worker is a separate isolation group, so use one worker for each identity that must stay unlinkable.

## Nym and Nox

`AnonRpcWorker.nym()` and `AnonRpcWorker.nox()` each start a worker over another network, with the same methods as a Tor worker:

```ts
const nym = AnonRpcWorker.nym();
const reduced = AnonRpcWorker.nym({ maxClients: 2, cover: "reduced" });
const nox = AnonRpcWorker.nox();
```

Nox is a demo network of 10 nodes that one team runs, so that team could link your calls to your IP address. Use it to try the network, not to protect anyone.

Both take `stateDir`, `cacheDir` and `maxClients`, and `nym` also takes `cover`. By default, each network keeps its state and cache in directories of its own, beside the Tor client's. A `start` takes the same options as `{ nym: {...} }` or `{ nox: {...} }`. [The crate's README](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#nym-and-nox) describes the options, the defaults, and how isolation and failures differ from Tor. A failed call carries its kind as `nymKind` or `noxKind` in the error's details, and `isTorExitFailure` is false for it.

## Testing without Tor

`AnonRpcWorker.direct()` is a worker that sends every call straight from your machine, without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests` does. Use it in your own tests to run your code against local servers without bootstrapping Tor. Its `fetch` reaches loopback and private networks, and it anonymizes nothing, so keep it out of production code. A replacing worker or pool takes `{ direct: true }` as its `start`.

## Replacing workers and pools

`ReplacingWorker` is a `fetch` that starts a worker on first use and starts another when the worker in use stops answering. It replaces the worker because a route can stop carrying calls without the worker failing. `ready()` starts a worker without a call.

`WorkerPool` runs one replacing worker per isolation group and counts every live worker, spares included, against `maxWorkers`. `pool.group(key)` returns the group named `key`. When a group needs a worker and the budget is spent, the group waits, first come, first served. The least recently used group then gives up its worker after that worker's calls and response bodies finish, or at the call deadline. The anon-rpc crate runs both types by the rules of SPEC §5.1 and §5.2. Which traffic shares a group is the host's decision.

Both constructors take the following options:

| Option | Taken by | Description |
| --- | --- | --- |
| `start` | Both | How every worker starts: `{ tor: { stateDir, cacheDir } }`, `{ nym: {...} }`, `{ nox: {...} }` or `{ direct: true }`. |
| `callTimeoutMs` | Both | How long a call can take after the worker is ready, to the end of its response body. A call with no response head by then fails with `timeout` and counts against the route; a body still open then errors with `timeout`. Without `callTimeoutMs`, a route that stops responding after the worker's first answer is never replaced. `pool.group(key, { callTimeoutMs })` sets it for one group, for example one that downloads large files. |
| `readyTimeoutMs` | Both | How long starting a worker and its `ready` together can take. A Tor, Nym or Nox worker whose bootstrap waits to retry at that point fails with `timeout` and a message that gives the bootstrap's last failure. The error carries that failure's `torKind`, `nymKind` or `noxKind`, such as `ClockSkew`, unless a `torKind` is one of an exit failure. |
| `maxWorkers` | `WorkerPool` | Required. The most workers alive at once, over every group and every spare. |
| `spare` | `WorkerPool` | How many started workers to keep for groups that have none. Default: `0`. |
| `idleCloseMs` | `WorkerPool` | How long a group's worker can go with no call pending before it closes. `pool.group(key, { idleCloseMs })` sets it for one group. |

Both types also supervise each call:

- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `isTorExitFailure(error)`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one might have arrived, so for a call that is not safe to repeat, set `redirect` to `manual` or `error` on the first attempt and on every resend.
- **Start failures.** A start that fails retires its worker, and the next call starts another.

A failure whose `torKind`, on the error or its `cause`, is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Build the add-on

In a checkout of this repository, the following commands build the add-on for the host with the Rust toolchain that the `rust-toolchain.toml` file pins:

```sh
bun install --cwd packages/node
npm --prefix packages/node run build
```

The package then loads that build in place of a platform package.

To build for another target that `addon.targets` in the `package.json` file lists, pass its target triple to the build script:

```sh
npm --prefix packages/node run build -- --target TARGET_TRIPLE
```

Replace `TARGET_TRIPLE` with a triple from that list, such as `aarch64-unknown-linux-gnu`.

## Tests

The first command runs the tests, and the second adds the checks against the live Tor, Nym and Nox networks and mainnet:

```sh
npm --prefix packages/node test
ANON_RPC_LIVE=1 npm --prefix packages/node test
```
