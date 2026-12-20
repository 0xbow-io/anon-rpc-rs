use anon_rpc::{AnonRpcWorker, Body, Request, TorConfig};

#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    let url = std::env::args()
        .nth(1)
        .ok_or("usage: eth_block_number <rpc-url>")?;

    let worker = AnonRpcWorker::tor(TorConfig::default());

    let request = Request::post(url)
        .header("content-type", "application/json")?
        .with_body(Body::from(
            r#"{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}"#,
        ));
    let response = worker.fetch(request).await?;
    let body = response.into_body().bytes().await?;
    println!("{}", String::from_utf8_lossy(&body));

    worker.close();
    Ok(())
}
