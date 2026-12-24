# anon-rpc-node

`anon-rpc-node` is the Node-API add-on behind `@0xbow/anon-rpc-rs-node`. It runs `anon-rpc` workers for the package's JavaScript facade, which owns the public API.

Start documents, request heads and log entries cross the add-on as the wire's JSON, which `anon-rpc-wire` parses and renders. A failure rejects with an `Error` whose message is a wire `Failure`, and the facade turns it into an `RpcError`. Every export catches a panic. A panic in an async export rejects with an `internal-error` failure, and a panic in a synchronous one throws an `Error` with the message `native bridge call failed`.

The add-on runs each call on its worker's network loop, and a replacing worker runs on one loop with every worker it starts. Calls of a pool's groups run on the add-on's own loop. A worker runs at most 1,024 calls at once on its loop, and a call past that rejects with `queue-full`. Calls follow these lifetime rules:

- Dropping a worker's last clone closes it, which fails its unread bodies. A response keeps its worker open for as long as the response lives.
- An operation hands over its result once, the first time the facade asks for it.
- Dropping a pending log take cancels it, and a cancelled take consumes no entry.
- Dropping a fetch in flight cancels the fetch and fails an unfinished streamed body. Cancelling a fetch has no effect after its headers arrive.
- A streamed request body takes each chunk when the request reads it. Ending the body finishes the request, and failing the body fails the fetch.
- A response body returns its next chunk, or `null` at its end, and the facade can cancel its transfer.
- A response head carries the body's bytes that arrived with it, at most 16 chunks of them, and says whether the body ended. A small body then costs no read promise and no task on the loop: each read was a threadsafe function and a spawn, about 135K instructions of a 596K call. A body cancelled after it ended still reads as cancelled.
