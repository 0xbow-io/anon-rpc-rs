# anon-rpc-tower

`AnonRpcService` serves an `anon_rpc::AnonRpcWorker` as a `tower::Service` over `http::Request` and `http::Response`, for code built on the `http` and `http-body` crates.

```rust,no_run
# async fn run(worker: anon_rpc::AnonRpcWorker) -> Result<(), anon_rpc::Error> {
use anon_rpc_tower::AnonRpcService;
use tower_service::Service as _;

let mut service = AnonRpcService::new(worker);
let request = http::Request::get("https://example.org/").body(String::new()).unwrap();
let response = service.call(request).await?;
# Ok(())
# }
```

A request body that is complete at its first frame goes out with a `content-length`. Any other body streams, chunked on HTTP/1.1. The `Redirect` and `RequestFields` extensions of a request carry over, and a response carries its final URL as the `ResponseUrl` extension.

## Checks

The crate is a workspace of its own with its own `Cargo.lock`, so the root workspace resolves no third-party crate. Run its tests with `cargo test --manifest-path crates/anon-rpc-tower/Cargo.toml --locked`.
