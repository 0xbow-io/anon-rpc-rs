# @0xbow/anon-rpc-rs-node

Anonymized HTTP for Node applications. `AnonRpcWorker` is the browser harness's [`AnonRpcWorker`](../../impl/browser-harness/) API, name for name, so viem and ethers code moves over unchanged. Construct it from a specifier address, optionally await `ready`, `fetch`, pull logs with `acceptLog`, and `close()`. The worker runs the hash-pinned worker bundle in an embedded sandbox, or `AnonRpcWorker.tor()` sends every request over a native Tor client inside your process. Both come from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through a Node-API add-on.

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
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/0xbow-anon-rpc-rs-node-0.4.0-beta.3.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/0xbow-anon-rpc-rs-node-darwin-arm64-0.4.0-beta.3.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/0xbow-anon-rpc-rs-node-darwin-x64-0.4.0-beta.3.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.4.0-beta.3.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.4.0-beta.3.tgz \
  https://github.com/0xbow-io/anon-rpc-rs/releases/download/v0.4.0-beta.3/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.4.0-beta.3.tgz
```

Then depend on the package's tar file, and resolve every platform package from its tar file with the override field your package manager reads. The package lists all five platform packages as optional dependencies, so the package manager looks up any platform package left out of the overrides on the npm registry. npm and Bun read `overrides`:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-node": "file:./vendor/0xbow-anon-rpc-rs-node-0.4.0-beta.3.tgz"
  },
  "overrides": {
    "@0xbow/anon-rpc-rs-node-darwin-arm64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-arm64-0.4.0-beta.3.tgz",
    "@0xbow/anon-rpc-rs-node-darwin-x64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-x64-0.4.0-beta.3.tgz",
    "@0xbow/anon-rpc-rs-node-linux-x64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.4.0-beta.3.tgz",
    "@0xbow/anon-rpc-rs-node-linux-arm64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.4.0-beta.3.tgz",
    "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "file:./vendor/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.4.0-beta.3.tgz"
  }
}
```

pnpm reads the same map under `pnpm.overrides`:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-node": "file:./vendor/0xbow-anon-rpc-rs-node-0.4.0-beta.3.tgz"
  },
  "pnpm": {
    "overrides": {
      "@0xbow/anon-rpc-rs-node-darwin-arm64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-arm64-0.4.0-beta.3.tgz",
      "@0xbow/anon-rpc-rs-node-darwin-x64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-x64-0.4.0-beta.3.tgz",
      "@0xbow/anon-rpc-rs-node-linux-x64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.4.0-beta.3.tgz",
      "@0xbow/anon-rpc-rs-node-linux-arm64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.4.0-beta.3.tgz",
      "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "file:./vendor/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.4.0-beta.3.tgz"
    }
  }
}
```

Yarn 4 reads the map under `resolutions` and requires `nodeLinker: node-modules` in the `.yarnrc.yml` file:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-node": "file:./vendor/0xbow-anon-rpc-rs-node-0.4.0-beta.3.tgz"
  },
  "resolutions": {
    "@0xbow/anon-rpc-rs-node-darwin-arm64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-arm64-0.4.0-beta.3.tgz",
    "@0xbow/anon-rpc-rs-node-darwin-x64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-x64-0.4.0-beta.3.tgz",
    "@0xbow/anon-rpc-rs-node-linux-x64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.4.0-beta.3.tgz",
    "@0xbow/anon-rpc-rs-node-linux-arm64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.4.0-beta.3.tgz",
    "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "file:./vendor/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.4.0-beta.3.tgz"
  }
}
```

## Quick start

The following example starts the passthrough worker from its specifier contract on mainnet and sends one JSON-RPC call through it:

```ts
import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-node";

const worker = new AnonRpcWorker({
  // The anonymizing network's specifier contract, on mainnet.
  address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
  preExisting: {
    // Reads the specifier contract once; any EIP-1193-style provider works.
    rpcProvider: {
      request: async ({ method, params }) => {
        const response = await fetch("https://ethereum-rpc.publicnode.com", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
        });
        return ((await response.json()) as { result: unknown }).result;
      },
    },
  },
});

// A standard fetch, routed through the hash-pinned worker.
const res = await worker.fetch("https://ethereum-rpc.publicnode.com", {
  method: "POST",
  headers: { "content-type": "application/json" },
  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_blockNumber", params: [] }),
});
const { result } = (await res.json()) as { result: string };
console.log(result);

worker.close();
```

The passthrough worker fulfills calls with an ordinary fetch: it exercises the sandbox and hash pinning and anonymizes nothing. The sandbox has no `WebAssembly` and no nested `Worker`, so the tor-js, Nym, and Nox workers don't run in it. Their `ready` fails, and the package doesn't substitute Tor for them. For Tor, construct `AnonRpcWorker.tor()`.

To use the worker with viem, pass its `fetch` to the `http` transport:

```ts
const client = createPublicClient({ chain: mainnet, transport: http(url, { fetchFn: worker.fetch }) });
```

## Fetch

`fetch` takes the same arguments as the global `fetch` and is bound to its worker, so it works as a free function. It resolves when the response headers arrive, with a `Response` whose body is a `ReadableStream` that yields chunks as they arrive. `response.url` is the final URL after redirects. `https` URLs are verified inside your process against the Mozilla roots, so a Tor exit sees only ciphertext; `.onion` hosts work too. The following rules apply to requests and responses:

- A request body that is a `ReadableStream`, or the body of a `Request` passed as the input, streams as the request reads it. It can't be sent twice, so a redirect other than 303 fails with `unsupported`. The package buffers other bodies, which a redirect can resend.
- Aborting the request's `signal`, canceling the response body or its reader, or calling `close()` cancels the native transfer. A response keeps its worker open while the response is reachable, so dropping the worker doesn't fail a body that is still being read. A response abandoned without being read or canceled holds its transfer and its worker until it is garbage collected.
- `fetch` uses the method, URL, headers, body, redirect mode, and signal. Cookie, cache, credential, and mode options don't apply.
- Any other member of `init` is a forwarded entry (SPEC §9.1): an embedded worker receives it as a member of its `requestInit`. Its value is copied when `fetch` is called and must be a plain value (§9.4: JSON, plus `undefined`, `Uint8Array` and `ArrayBuffer`), or the `fetch` rejects with a `TypeError`. A `tor()` worker reads `anonOptions.isolationKey` (§9.3) by [the crate's isolation rules](https://github.com/0xbow-io/anon-rpc-rs/tree/main/crates/anon-rpc#isolation).

## Embedded workers

`new AnonRpcWorker({ address, config, preExisting: { rpcProvider } })` reads the specifier's `workerHash()` and `workerResolvers()` through `rpcProvider`, fetches the bundle from the first resolver that serves bytes with that hash, and runs only those bytes. `AnonRpcWorker.bundle(bytes, { config })` runs bundle bytes you already hold, identified by their keccak256 hash.

- The specifier read and the bundle fetch are not anonymized.
- `config` is a plain value (SPEC §9.4): JSON, plus `undefined`, `Uint8Array` and `ArrayBuffer`, with numbers delivered exactly. It reaches the worker as `anonRpcWorker.config`. Any other value throws a `TypeError`.
- `storageDir` sets where worker storage lives, with one namespace per specifier address or bundle hash. It defaults to `anon-rpc/worker-storage` in the platform's local data directory.
- Inside the worker, `fetch` refuses loopback and private network addresses unless `allowPrivateNetworks` is `true`.
- `specifierChainId` is the ID of the chain that the specifier contract is published on. When it is set, the worker asks the provider for `eth_chainId` before the specifier read, and `ready` fails with `protocol-error` on any other chain. It does not limit the chains the worker's fetches reach.
- `expectedWorkerHash` is the bundle hash the host requires, as `0x` and 64 hex digits. When it is set, the worker compares it with the specifier's `workerHash()` before fetching any bundle, and `ready` fails with `protocol-error` when they differ; a malformed value fails with `unsupported`.

## Errors, logs, and directories

Failures are `RpcError` objects. Each `code` is one of the specification's error codes, listed in `ErrorCode`, or a code that the worker reports for a failure. The error also carries the failure's details (SPEC §8) as properties of the `RpcError`, plain values keyed by name, such as `torKind` from a Tor worker. Messages that the library writes never contain request or response content. Log arguments and messages that a worker writes might contain both.

`acceptLog({ signal })` returns the worker's log entries one at a time; an aborted call consumes no entry. A worker retains up to 1,000 undelivered entries and drops the oldest after that. Entries retained before `close()` stay readable after it.

`AnonRpcWorker.tor({ stateDir, cacheDir })` sets the directories the Tor client uses. By default, state lives in `anon-rpc/tor-state` in the platform's local data directory and the cache in `anon-rpc/tor-cache` in the platform's cache directory. Workers with equal directories share one Tor client. Each worker is a separate isolation group, so use one worker for each identity that must stay unlinkable.

## Testing without Tor

`AnonRpcWorker.direct()` is a worker that sends every call straight from your machine, without Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests` does. Use it in your own tests to run your code against local servers without bootstrapping Tor. Its `fetch` reaches loopback and private networks, and it anonymizes nothing, so keep it out of production code. A replacing worker or pool takes `{ direct: true }` as its `start`.

## Replacing workers and pools

`ReplacingWorker` is a `fetch` that starts a worker on first use and starts another when the worker in use stops answering. It replaces the worker because a route can stop carrying calls without the worker failing. `ready()` starts a worker without a call.

`WorkerPool` runs one replacing worker per isolation group and counts every live worker, spares included, against `maxWorkers`. `pool.group(key)` returns the group named `key`. When a group needs a worker and the budget is spent, the group waits, first come, first served. The least recently used group then gives up its worker after that worker's calls and response bodies finish, or at the call deadline. The anon-rpc crate runs both types by the rules of SPEC §5.1 and §5.2. Which traffic shares a group is the host's decision.

Both constructors take the following options:

| Option | Taken by | Description |
| --- | --- | --- |
| `start` | Both | How every worker starts: `{ tor: { stateDir, cacheDir } }`, `{ direct: true }`, `{ specifier: workerInit }`, or `{ bundle, init }`. A specifier start reads the specifier through `workerInit.preExisting.rpcProvider`. |
| `callTimeoutMs` | Both | How long a call can take after the worker is ready, to the end of its response body. A call with no response head by then fails with `timeout` and counts against the route; a body still open then errors with `timeout`. Without `callTimeoutMs`, a route that stops responding after the worker's first answer is never replaced. |
| `readyTimeoutMs` | Both | How long starting a worker and its `ready` together can take. |
| `maxWorkers` | `WorkerPool` | Required. The most workers alive at once, over every group and every spare. |
| `spare` | `WorkerPool` | How many started workers to keep for groups that have none. Default: `0`. |
| `idleCloseMs` | `WorkerPool` | How long a group's worker can go with no call pending before it closes. `pool.group(key, { idleCloseMs })` sets it for one group. |

Both types also supervise each call:

- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `isTorExitFailure(error)`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one may have arrived, so for a call that is not safe to repeat, set `redirect` to `manual` or `error` on the first attempt and on every resend.
- **Hash refusal.** When a start fails because the specifier pins a bundle other than `expectedWorkerHash`, no other worker starts. That call, every waiting call, and every later `fetch` and `ready()` fail with the same error until `close()`. In a pool, it also fails later `group()` calls, later starts, and spare refills; a group whose worker is already running or starting keeps it. Other start failures still retire the worker and restart.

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

The first command runs the tests, and the second adds the checks against the live Tor network and mainnet:

```sh
npm --prefix packages/node test
ANON_RPC_LIVE=1 npm --prefix packages/node test
```
