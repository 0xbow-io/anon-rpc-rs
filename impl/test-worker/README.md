# anon-rpc test worker

The worker that the repository's [end-to-end test](../test/run-e2e.mjs) drives. It exercises the capability surface
(§7 to §13): plain `fetch` passthrough, routing a call with an `x-kps-addr: <addr>`
header over a real KPS stream, and a call counter persisted in §11 storage. The worker returns the
counter in an `x-anon-rpc-call-count` header, and the count survives worker
restarts and page reloads.

The template for an anon-client is the [passthrough worker](../passthrough-worker),
the minimal conforming worker. To start an anon-client, copy that directory.

To build the bundle and type-check the worker, run the following:

```sh
npm run build       # esbuild → dist/test-worker.js (hashed by the end-to-end test)
npm run typecheck
```
