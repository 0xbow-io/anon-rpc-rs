# anon-rpc passthrough worker

The minimal [anon-rpc](../../SPEC.md) worker and the §3.2 conformance target:
an `acceptCall` loop that fulfills every fetch call with a plain `fetch`
passthrough. That plain `fetch` is the one call a production anon-client
replaces with anonymized routing, for example over `anonRpcWorker.kps`.

To write an anon-client, copy this directory. It's self-contained:

- [`src/spec-types.ts`](src/spec-types.ts) holds a *copy* of the worker-facing
  spec types (§7 to §13). A worker is a standalone artifact identified by the
  hash of its bytes (§4), with no build-time dependency on any harness. In this
  repository, `cargo xtask generate` writes the file from
  [`harness-core/src/worker-types.ts`](../harness-core/src/worker-types.ts).
- The only platform a worker can rely on is the global `anonRpcWorker`
  capability object (§7). This template also uses ambient `fetch`, which is
  the part you replace.

For a worker that exercises the wider capability surface (KPS streams,
persistent storage), see the [test worker](../test-worker), which the
repository's end-to-end test drives.

To build the bundle and type-check the worker, run the following:

```sh
npm run build       # esbuild → dist/passthrough-worker.js (the hashable §4 artifact)
npm run typecheck
```

The bundle is a single immediately invoked function expression (IIFE) file. A
specifier contract's `workerHash()` pins the `keccak256` hash of its bytes.
