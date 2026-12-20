use alloy_rpc_client::RpcClient;
use anon_rpc::AnonRpcWorker;
use anon_rpc_alloy::AnonRpcTransport;
use tokio::{
    io::{AsyncReadExt as _, AsyncWriteExt as _},
    net::TcpListener,
};

async fn server(status: &'static str, reply: &'static str) -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    tokio::spawn(async move {
        let (mut stream, _) = listener.accept().await.unwrap();
        let mut request = Vec::new();
        let mut buffer = [0; 4096];
        while !request.ends_with(b"}") {
            let read = stream.read(&mut buffer).await.unwrap();
            assert_ne!(read, 0, "the client closed before its request ended");
            request.extend_from_slice(&buffer[..read]);
        }
        let text = String::from_utf8(request).unwrap();
        assert!(
            text.contains("content-type: application/json\r\n"),
            "{text}"
        );
        assert!(text.contains("\"method\":\"eth_blockNumber\""), "{text}");
        let response = format!(
            "HTTP/1.1 {status}\r\ncontent-length: {}\r\n\r\n{reply}",
            reply.len()
        );
        stream.write_all(response.as_bytes()).await.unwrap();
    });
    port
}

fn client(port: u16) -> RpcClient {
    let transport = AnonRpcTransport::new(
        AnonRpcWorker::direct_for_tests(),
        format!("http://127.0.0.1:{port}/"),
    );
    RpcClient::new(transport, false)
}

#[tokio::test]
async fn sends_json_rpc_through_the_worker() {
    let port = server("200 OK", r#"{"jsonrpc":"2.0","id":0,"result":"0x10"}"#).await;
    let block: String = client(port)
        .request_noparams("eth_blockNumber")
        .await
        .unwrap();
    assert_eq!(block, "0x10");
}

#[tokio::test]
async fn an_error_status_with_a_json_rpc_error_is_that_error() {
    let reply = r#"{"jsonrpc":"2.0","id":0,"error":{"code":-32000,"message":"limited"}}"#;
    let port = server("429 Too Many Requests", reply).await;
    let error = client(port)
        .request_noparams::<String>("eth_blockNumber")
        .await
        .unwrap_err();
    assert_eq!(
        error.as_error_resp().map(|payload| payload.code),
        Some(-32000)
    );
}

#[tokio::test]
async fn an_error_status_without_one_is_an_http_error() {
    let port = server("503 Service Unavailable", "busy}").await;
    let error = client(port)
        .request_noparams::<String>("eth_blockNumber")
        .await
        .unwrap_err();
    let http = error
        .as_transport_err()
        .and_then(|kind| kind.as_http_error());
    assert_eq!(http.map(|http| http.status), Some(503));
}

#[test]
fn debug_omits_the_url() {
    let transport = AnonRpcTransport::new(AnonRpcWorker::direct_for_tests(), "https://key@rpc/");
    assert!(!format!("{transport:?}").contains("key"));
}
