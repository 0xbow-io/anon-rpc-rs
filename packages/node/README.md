# @0xbow-io/anon-rpc-rs-node

Anonymized HTTP for Node applications. `AnonRpcWorker` is the browser harness's [`AnonRpcWorker`](../../impl/browser-harness/) API, name for name, so viem and ethers code moves over unchanged: construct it from a specifier address, optionally await `ready`, `fetch`, pull logs with `acceptLog`, and `close()`. The worker runs the hash-pinned worker bundle in an embedded sandbox, or `AnonRpcWorker.tor()` sends every request over a native [Arti](https://gitlab.torproject.org/tpo/core/arti) Tor client in your process. Both come from the Rust crate [`anon-rpc`](../../crates/anon-rpc/) through a Node-API add-on.

Requires Node 24 or later.

## Install

The package is published to GitHub Packages. Point the `@0xbow-io` scope at it in your project's `.npmrc`, with a GitHub token that has the `read:packages` scope:

```ini
@0xbow-io:registry=https://npm.pkg.github.com
//npm.pkg.github.com/:_authToken=${GITHUB_TOKEN}
```

```sh
npm install @0xbow-io/anon-rpc-rs-node
```

The native add-on comes prebuilt in a platform package that npm installs alongside, so no Rust toolchain is needed. The supported platforms are macOS on Apple silicon and Intel (`darwin-arm64`, `darwin-x64`), Linux with glibc 2.28 or later on x64 and arm64 (`linux-x64-gnu`, `linux-arm64-gnu`), and Windows on x64 (`win32-x64-msvc`). On any other platform, including Linux with musl, importing the package throws an `Error` naming the platform.

## Quick start

```ts
import { AnonRpcWorker } from "@0xbow-io/anon-rpc-rs-node";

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

The address above is the passthrough worker, which fulfills calls with an ordinary fetch: it exercises the sandbox and hash pinning without anonymizing anything. For Tor, construct `AnonRpcWorker.tor()` instead; the sandbox has no `WebAssembly`, so the tor-js worker does not run here.

With viem, pass the worker's `fetch` to the `http` transport:

```ts
const client = createPublicClient({ chain: mainnet, transport: http(url, { fetchFn: worker.fetch }) });
```

## Fetch

`fetch` takes the same arguments as the global `fetch` and is bound to its worker, so it works as a free function. It resolves once the response headers arrive, with a `Response` whose body is a `ReadableStream` that yields chunks as they arrive. `response.url` is the final URL after redirects. `https` URLs are verified inside your process against the Mozilla roots, so a Tor exit sees only ciphertext; `.onion` hosts work too.

- A request body that is a `ReadableStream`, or the body of a `Request` passed as the input, streams as the request reads it. It cannot be sent twice, so a redirect other than 303 fails with `unsupported`. Other bodies are buffered and can be resent.
- Aborting the request's `signal`, canceling the response body or its reader, or calling `close()` cancels the native transfer. A response keeps its worker open while it is reachable, so dropping the worker does not fail a body still being read; a response abandoned without being read or cancelled holds its transfer and its worker until it is garbage collected.
- Only the method, URL, headers, body, redirect mode, and signal are used. Cookie, cache, credential, and mode options do not apply.

## Embedded workers

`new AnonRpcWorker({ address, config, preExisting: { rpcProvider } })` reads the specifier's `workerHash()` and `workerResolvers()` through `rpcProvider`, fetches the bundle from the first resolver that serves bytes with that hash, and runs only those bytes. `AnonRpcWorker.bundle(bytes, { config })` runs bundle bytes you already hold, identified by their keccak256 hash.

- The specifier read and the bundle fetch are not anonymized.
- `config` is `null`, a boolean, a finite number, a string, a `Uint8Array`, an array, or a plain object of these, and reaches the worker as `anonRpcWorker.config`. Any other value throws an `RpcError` with code `unsupported`.
- `storageDir` sets where worker storage lives. It defaults to `<platform data dir>/anon-rpc/worker-storage`, with one namespace per specifier address or bundle hash.
- The worker's own `fetch` refuses loopback and private networks unless `allowPrivateNetworks` is set.

## Errors, logs, and directories

Failures are `RpcError`s whose `code` is one of the specification's error codes, listed in `ErrorCode`, or the code a worker gave its own failure. Messages the library writes never contain request or response content; a worker's log arguments and messages are its own and may.

`acceptLog({ signal })` returns the worker's log entries one at a time; an aborted call consumes no entry. Entries retained before `close()` stay readable after it. Up to 1,000 undelivered entries are kept.

`AnonRpcWorker.tor({ stateDir, cacheDir })` names the directories Arti uses, by default `<platform data dir>/anon-rpc/tor-state` and `<platform cache dir>/anon-rpc/tor-cache`. Workers with equal directories share one Tor client; each worker is its own isolation group, so use one worker for each identity that must stay unlinkable.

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
