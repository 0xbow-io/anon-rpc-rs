//! The README quick start: `eth_blockNumber` over Tor.
//!
//! `cargo run -p anon-rpc --example eth_block_number -- https://rpc.example/`

use anon_rpc::{AnonRpcWorker, Body, TorConfig};
use http_body_util::BodyExt;

#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    let url = std::env::args()
        .nth(1)
        .ok_or("usage: eth_block_number <rpc-url>")?;

    // Starts bootstrapping Tor in the background and returns at once.
    let worker = AnonRpcWorker::tor(TorConfig::default());

    // A standard HTTP request, sent over Tor.
    let request = http::Request::post(url)
        .header("content-type", "application/json")
        .body(Body::from(
            r#"{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}"#,
        ))?;
    let response = worker.fetch(request).await?;
    let body = response.into_body().collect().await?.to_bytes();
    println!("{}", String::from_utf8_lossy(&body));

    worker.close(); // fails anything still in flight with `closed`
    Ok(())
}
