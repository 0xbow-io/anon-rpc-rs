# anon-rpc-alloy

`AnonRpcTransport` is an alloy transport that sends JSON-RPC through an `anon_rpc::AnonRpcWorker`.

```rust,no_run
# async fn run(worker: anon_rpc::AnonRpcWorker) -> Result<(), Box<dyn std::error::Error>> {
use alloy_rpc_client::RpcClient;
use anon_rpc_alloy::AnonRpcTransport;

let client = RpcClient::new(AnonRpcTransport::new(worker, "https://rpc.example/"), false);
let block: String = client.request_noparams("eth_blockNumber").await?;
# Ok(())
# }
```

The transport's `Debug` output omits the endpoint URL, which can carry an API key.

## Checks

The crate is a workspace of its own with its own `Cargo.lock`, so the root workspace resolves no third-party crate. Run its tests with `cargo test --manifest-path crates/anon-rpc-alloy/Cargo.toml --locked`.
