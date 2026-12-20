use super::{
    ADDRESS, ANON_RPC_STATUS_OK, ANON_RPC_STATUS_UNSUPPORTED, BUNDLE, anon_rpc_worker_direct,
    anon_rpc_worker_free, direct_worker, empty, fetch_buffered, from_bundle, json, json_rpc,
    new_worker, url,
};

#[test]
fn the_specifier_and_bundle_constructors_refuse_and_start_nothing() {
    let (status, worker, provider, error) = new_worker(&format!(r#"{{"address":"{ADDRESS}"}}"#));
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{error}");
    assert_eq!((worker, provider), (0, 0));
    assert_eq!(error["message"], anon_rpc_wire::NO_BUNDLE_HOST);

    let (status, worker, error) = from_bundle(BUNDLE, "{}");
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{error}");
    assert_eq!(worker, 0);
    assert_eq!(error["message"], anon_rpc_wire::NO_BUNDLE_HOST);
}

#[test]
fn the_direct_constructor_needs_somewhere_to_put_its_worker() {
    let mut error = empty();
    let status = unsafe { anon_rpc_worker_direct(std::ptr::null_mut(), &raw mut error) };
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED);
    assert_eq!(json(error)["message"], "a required output pointer is null");
}

#[test]
fn a_buffered_fetch_crosses_whole() {
    let worker = direct_worker();
    let request = format!(
        r#"{{"head": {{"method": "post", "url": "{}"}}, "body": "AQI="}}"#,
        url(json_rpc(b"ok"))
    );
    let (status, response) = fetch_buffered(worker, &request);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{response}");
    assert_eq!(response["status"], 200);
    assert_eq!(response["body"], "b2s=");
    let (status, error) = fetch_buffered(
        worker,
        r#"{"head": {"url": "http://x.invalid/"}, "body": "***"}"#,
    );
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED);
    assert_eq!(error["message"], "the request body is not base64");
    anon_rpc_worker_free(worker);
}
