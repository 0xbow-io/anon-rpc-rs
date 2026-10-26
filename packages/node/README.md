# @0xbow/anon-rpc-rs-node

Anonymized HTTP for Node applications. `AnonRpcWorker` is the browser harness's [`AnonRpcWorker`](../../impl/browser-harness/) API, name for name, so viem and ethers code moves over unchanged: construct it from a specifier address, optionally await `ready`, `fetch`, pull logs with `acceptLog`, and `close()`. The worker runs the hash-pinned worker bundle in an embedded sandbox, or `AnonRpcWorker.tor()` sends every request over a native [Arti](https://gitlab.torproject.org/tpo/core/arti) Tor client in your process. Both come from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through a Node-API add-on.

Requires Node 22.13 or later.

## Install

The package and its prebuilt add-ons are assets of this repository's GitHub releases. The repository is private, so downloading them with [`gh`](https://cli.github.com/) needs an account with read access to it. Download the package and all five platform packages into `vendor/`:

```sh
gh release download v0.4.0-alpha.7 --repo 0xbow-io/anon-rpc-rs --dir vendor --pattern '0xbow-anon-rpc-rs-node-*'
```

Then depend on the package's tarball, and resolve every platform package from its tarball with the override field your package manager reads. The package lists all five as optional dependencies, so a platform package left out of the overrides is looked up on the npm registry instead. npm and Bun read `overrides`:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-node": "file:./vendor/0xbow-anon-rpc-rs-node-0.4.0-alpha.7.tgz"
  },
  "overrides": {
    "@0xbow/anon-rpc-rs-node-darwin-arm64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-arm64-0.4.0-alpha.7.tgz",
    "@0xbow/anon-rpc-rs-node-darwin-x64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-x64-0.4.0-alpha.7.tgz",
    "@0xbow/anon-rpc-rs-node-linux-x64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.4.0-alpha.7.tgz",
    "@0xbow/anon-rpc-rs-node-linux-arm64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.4.0-alpha.7.tgz",
    "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "file:./vendor/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.4.0-alpha.7.tgz"
  }
}
```

pnpm reads the same map under `pnpm.overrides`:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-node": "file:./vendor/0xbow-anon-rpc-rs-node-0.4.0-alpha.7.tgz"
  },
  "pnpm": {
    "overrides": {
      "@0xbow/anon-rpc-rs-node-darwin-arm64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-arm64-0.4.0-alpha.7.tgz",
      "@0xbow/anon-rpc-rs-node-darwin-x64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-x64-0.4.0-alpha.7.tgz",
      "@0xbow/anon-rpc-rs-node-linux-x64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.4.0-alpha.7.tgz",
      "@0xbow/anon-rpc-rs-node-linux-arm64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.4.0-alpha.7.tgz",
      "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "file:./vendor/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.4.0-alpha.7.tgz"
    }
  }
}
```

Yarn 4 reads it under `resolutions`, with `nodeLinker: node-modules` set in `.yarnrc.yml`:

```json
{
  "dependencies": {
    "@0xbow/anon-rpc-rs-node": "file:./vendor/0xbow-anon-rpc-rs-node-0.4.0-alpha.7.tgz"
  },
  "resolutions": {
    "@0xbow/anon-rpc-rs-node-darwin-arm64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-arm64-0.4.0-alpha.7.tgz",
    "@0xbow/anon-rpc-rs-node-darwin-x64": "file:./vendor/0xbow-anon-rpc-rs-node-darwin-x64-0.4.0-alpha.7.tgz",
    "@0xbow/anon-rpc-rs-node-linux-x64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-x64-gnu-0.4.0-alpha.7.tgz",
    "@0xbow/anon-rpc-rs-node-linux-arm64-gnu": "file:./vendor/0xbow-anon-rpc-rs-node-linux-arm64-gnu-0.4.0-alpha.7.tgz",
    "@0xbow/anon-rpc-rs-node-win32-x64-msvc": "file:./vendor/0xbow-anon-rpc-rs-node-win32-x64-msvc-0.4.0-alpha.7.tgz"
  }
}
```

The native add-on comes prebuilt in the platform package, so no Rust toolchain is needed. The supported platforms are macOS on Apple silicon and Intel (`darwin-arm64`, `darwin-x64`), Linux with glibc 2.28 or later on x64 and arm64 (`linux-x64-gnu`, `linux-arm64-gnu`), and Windows on x64 (`win32-x64-msvc`). On any other platform, including Linux with musl, importing the package throws an `Error` naming the platform.

## Quick start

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

The address above is the passthrough worker, which fulfills calls with an ordinary fetch: it exercises the sandbox and hash pinning without anonymizing anything. For Tor, construct `AnonRpcWorker.tor()` instead; the sandbox has no `WebAssembly`, so the tor-js worker does not run here. Neither do the Nym and Nox workers, which need `WebAssembly` or a nested `Worker`: their `ready` fails, and nothing substitutes Tor for them.

With viem, pass the worker's `fetch` to the `http` transport:

```ts
const client = createPublicClient({ chain: mainnet, transport: http(url, { fetchFn: worker.fetch }) });
```

## Fetch

`fetch` takes the same arguments as the global `fetch` and is bound to its worker, so it works as a free function. It resolves once the response headers arrive, with a `Response` whose body is a `ReadableStream` that yields chunks as they arrive. `response.url` is the final URL after redirects. `https` URLs are verified inside your process against the Mozilla roots, so a Tor exit sees only ciphertext; `.onion` hosts work too.

- A request body that is a `ReadableStream`, or the body of a `Request` passed as the input, streams as the request reads it. It cannot be sent twice, so a redirect other than 303 fails with `unsupported`. Other bodies are buffered and can be resent.
- Aborting the request's `signal`, canceling the response body or its reader, or calling `close()` cancels the native transfer. A response keeps its worker open while it is reachable, so dropping the worker does not fail a body still being read; a response abandoned without being read or cancelled holds its transfer and its worker until it is garbage collected.
- The method, URL, headers, body, redirect mode, and signal are used. Cookie, cache, credential, and mode options do not apply.

- Any other member of `init` is a forwarded entry (SPEC §9.1): an embedded worker receives it as a member of its `requestInit`. Its value is copied when `fetch` is called and must be a plain value (§9.4: JSON, plus `undefined`, `Uint8Array` and `ArrayBuffer`), or the `fetch` rejects with a `TypeError`. A `tor()` worker reads `anonOptions.isolationKey` (§9.3), a string of 1 to 256 bytes: calls with different keys never share a circuit or a connection.

## Embedded workers

`new AnonRpcWorker({ address, config, preExisting: { rpcProvider } })` reads the specifier's `workerHash()` and `workerResolvers()` through `rpcProvider`, fetches the bundle from the first resolver that serves bytes with that hash, and runs only those bytes. `AnonRpcWorker.bundle(bytes, { config })` runs bundle bytes you already hold, identified by their keccak256 hash.

- The specifier read and the bundle fetch are not anonymized.
- `config` is a plain value (SPEC §9.4): JSON, plus `undefined`, `Uint8Array` and `ArrayBuffer`, with numbers delivered exactly. It reaches the worker as `anonRpcWorker.config`. Any other value throws a `TypeError`.
- `storageDir` sets where worker storage lives. It defaults to `<platform data dir>/anon-rpc/worker-storage`, with one namespace per specifier address or bundle hash.
- The worker's own `fetch` refuses loopback and private networks unless `allowPrivateNetworks` is set.
- `specifierChainId` names the chain the specifier contract is published on. When it is set, the worker asks the provider for `eth_chainId` before the specifier read, and `ready` fails with `protocol-error` on any other chain. It does not limit the chains the worker's fetches reach.
- `expectedWorkerHash` is the bundle hash the host requires, as `0x` and 64 hex digits. When it is set, the worker compares it with the specifier's `workerHash()` before fetching any bundle, and `ready` fails with `protocol-error` when they differ; a malformed value fails with `unsupported`.

## Errors, logs, and directories

Failures are `RpcError`s whose `code` is one of the specification's error codes, listed in `ErrorCode`, or the code a worker gave its own failure. Messages the library writes never contain request or response content; a worker's log arguments and messages are its own and may.

`acceptLog({ signal })` returns the worker's log entries one at a time; an aborted call consumes no entry. Entries retained before `close()` stay readable after it. Up to 1,000 undelivered entries are kept.

`AnonRpcWorker.tor({ stateDir, cacheDir })` names the directories Arti uses, by default `<platform data dir>/anon-rpc/tor-state` and `<platform cache dir>/anon-rpc/tor-cache`. Workers with equal directories share one Tor client; each worker is its own isolation group, so use one worker for each identity that must stay unlinkable.

## Replacing workers and worker budgets

`ReplacingWorker` is a `fetch` that starts a worker on first use and starts a new one when the one in use stops answering, since a worker on a route that carries nothing never fails by itself. `WorkerPool` runs one replacing worker per isolation group and counts every worker alive against `maxWorkers`; `pool.group(key)` returns the group, and a group that needs a worker when the budget is spent waits, first come first served, while the least recently used group gives up its worker once that worker's calls and response bodies are done, or at the call deadline. Both run in the anon-rpc crate, by the rule of the specification's §5.1 and §5.2.

Each takes `start`, which names how every worker starts: `{ tor: { stateDir, cacheDir } }`, `{ specifier: workerInit }` (every worker reads its specifier through `workerInit.preExisting.rpcProvider`), or `{ bundle, init }`. `callTimeoutMs` bounds how long a call may wait for its response head once the worker is ready, and `readyTimeoutMs` how long a worker may take to start; the pool adds `spare` and `idleCloseMs`. Which traffic shares a group is yours to decide.

## Build the add-on

A checkout builds the add-on for its own host, with the Rust toolchain that `rust-toolchain.toml` pins, and then loads that build instead of a platform package:

```sh
npm --prefix packages/node install
npm --prefix packages/node run build
```

`npm run build -- --target <triple>` builds for one of the other targets that `napi.targets` in `package.json` lists.

## Tests

```sh
npm --prefix packages/node test
ANON_RPC_LIVE=1 npm --prefix packages/node test
```

The second command adds the checks against the live Tor network and mainnet.
