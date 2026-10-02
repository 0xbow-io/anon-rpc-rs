use alloy_rpc_client::RpcClient;
use http::{StatusCode, header::CONTENT_TYPE};
use http_body_util::BodyExt as _;

use super::{Fake, serve, text};

#[tokio::test]
async fn sends_json_rpc_through_the_worker() {
    let server = serve(|request: http::Request<hyper::body::Incoming>| async move {
        assert_eq!(request.headers()[CONTENT_TYPE], "application/json");
        let body = request.into_body().collect().await.unwrap().to_bytes();
        let call: serde_json::Value = serde_json::from_slice(&body).unwrap();
        assert_eq!(call["method"], "eth_blockNumber");
        let reply = serde_json::json!({ "jsonrpc": "2.0", "id": call["id"], "result": "0x10" });
        text(StatusCode::OK, reply.to_string())
    })
    .await;
    let worker = Fake::ready().worker();

    let client = RpcClient::new(
        worker.alloy_transport(server.url("/").parse().unwrap()),
        false,
    );
    let block: String = client.request_noparams("eth_blockNumber").await.unwrap();

    assert_eq!(block, "0x10");
}
