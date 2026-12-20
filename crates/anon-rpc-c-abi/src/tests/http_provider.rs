use super::{
    ANON_RPC_STATUS_INVALID_HANDLE, ANON_RPC_STATUS_NETWORK_ERROR, ANON_RPC_STATUS_OK,
    ANON_RPC_STATUS_UNSUPPORTED, Value, anon_rpc_http_provider_free,
    anon_rpc_http_provider_request, empty, http_provider, http_request, json, json_rpc, url,
};

#[test]
fn the_http_provider_returns_the_json_rpc_result() {
    let provider = http_provider(&url(json_rpc(
        br#"{"jsonrpc":"2.0","id":1,"result":"0x10"}"#,
    )));
    let (status, result) = http_request(provider, r#"{"method": "eth_blockNumber", "params": []}"#);
    assert_eq!((status, result), (ANON_RPC_STATUS_OK, Value::from("0x10")));
    assert_eq!(anon_rpc_http_provider_free(provider), ANON_RPC_STATUS_OK);
    assert_eq!(
        anon_rpc_http_provider_free(provider),
        ANON_RPC_STATUS_INVALID_HANDLE
    );
}

#[test]
fn the_http_provider_fails_a_json_rpc_error_with_network_error() {
    let provider = http_provider(&url(json_rpc(
        br#"{"jsonrpc":"2.0","id":1,"error":{"code":-32000,"message":"no"}}"#,
    )));
    let (status, error) = http_request(provider, r#"{"method": "eth_call", "params": []}"#);
    assert_eq!(status, ANON_RPC_STATUS_NETWORK_ERROR);
    assert_eq!(error["code"], "network-error");
    assert_eq!(error["message"], "RPC error -32000: no");
    anon_rpc_http_provider_free(provider);
}

#[test]
fn the_http_provider_refuses_a_malformed_call() {
    let provider = http_provider("http://127.0.0.1:9/");
    let (mut operation, mut error) = (0, empty());
    let call = r#"{"method": "eth_call"}"#;
    let status = unsafe {
        anon_rpc_http_provider_request(
            provider,
            call.as_ptr(),
            call.len(),
            &raw mut operation,
            &raw mut error,
        )
    };
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED);
    assert_eq!(json(error)["code"], "unsupported");
    anon_rpc_http_provider_free(provider);
}
