# anon-rpc-node

`anon-rpc-node` is the Node-API add-on behind `@0xbow/anon-rpc-rs-node`. It runs `anon-rpc` workers for the package's JavaScript facade, which owns the public API.

Config values, request heads and log entries cross the add-on as the wire's JSON, which `anon-rpc-wire` parses and renders. A failure rejects with an `Error` whose message is a wire `Failure`, and the facade turns it into an `RpcError`. Every export catches a panic. A panic in an async export rejects with an `internal-error` failure, and a panic in a synchronous one throws the `Error` that napi makes of it.

The add-on runs every call on its own runtime and follows these lifetime rules:

- The facade's provider is `(requestJson) => Promise<resultJson>`, where the request is `{"method", "params"}`. The add-on holds it weakly, so a worker alone doesn't keep the Node process alive.
- Dropping a worker's last clone closes it, which fails its unread bodies. A response keeps its worker open for as long as the response lives.
- An operation hands over its result once, the first time the facade asks for it.
- Dropping a pending log take cancels it, and a cancelled take consumes no entry.
- Dropping a fetch in flight cancels the fetch and fails an unfinished streamed body. Cancelling a fetch has no effect after its headers arrive.
- A streamed request body takes each chunk when the request reads it. Ending the body finishes the request, and failing the body fails the fetch.
- A response body returns its next chunk, or `null` at its end, and the facade can cancel its transfer.
