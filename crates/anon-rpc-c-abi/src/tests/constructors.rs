//! The specifier and bundle constructors, their provider, and buffered fetches.

#[allow(clippy::wildcard_imports)]
use super::*;

#[test]
fn the_specifier_constructor_reads_through_the_caller_provider() {
    use sha3::{Digest as _, Keccak256};

    let resolver = format!(
        "http://127.0.0.1:{}/w.js",
        respond_with(PASSTHROUGH.as_bytes())
    );
    let hash = Keccak256::digest(PASSTHROUGH.as_bytes());
    let init = format!(
        r#"{{"address":"{ADDRESS}","storage_dir":{:?},"allow_private_networks":true}}"#,
        storage_dir()
    );
    let (status, worker, provider, error) = new_worker(&init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");

    let server = thread::spawn(move || {
        let mut methods = Vec::new();
        loop {
            let (status, request) = next_request(provider);
            if status == ANON_RPC_STATUS_CLOSED {
                return methods;
            }
            assert_eq!(request["params"][0]["to"], ADDRESS);
            let data = match request["params"][0]["data"].as_str().unwrap() {
                "0x3898587d" => hash.to_vec(),
                "0x1c67ff29" => abi_strings(std::slice::from_ref(&resolver)),
                other => panic!("unexpected call {other}"),
            };
            let response = format!(r#"{{"result":"0x{}"}}"#, hex(&data));
            let id = request["id"].as_u64().unwrap();
            assert_eq!(respond(provider, id, &response).0, ANON_RPC_STATUS_OK);
            methods.push(request["method"].as_str().unwrap().to_owned());
        }
    });
    assert_eq!(wait_ready(worker).0, ANON_RPC_STATUS_OK);
    // The provider's requests end once the worker has its bundle.
    assert_eq!(server.join().unwrap(), ["eth_call", "eth_call"]);

    let operation = fetch(worker, &url(respond_with(b"ok")));
    let body = response_body(operation);
    assert_eq!(read(body).1, b"ok");

    anon_rpc_body_free(body);
    anon_rpc_operation_free(operation);
    assert_eq!(anon_rpc_provider_free(provider), ANON_RPC_STATUS_OK);
    anon_rpc_worker_free(worker);
}

#[test]
fn the_bundle_constructor_delivers_tagged_config_logs_and_worker_codes() {
    let bundle = r#"
const c = anonRpcWorker.config;
anonRpcWorker.log.info("config", c.bytes, c.list, c.map, undefined, NaN, { k: 1 });
anonRpcWorker.signalReady();
"#;
    let config = r#"{"map":[["bytes",{"bytes":"AQL/"}],["list",[1.5,"two",null,true]],["map",{"map":[["$bytes","x"]]}]]}"#;
    let init = format!(r#"{{"config":{config},"storage_dir":{:?}}}"#, storage_dir());
    let (status, worker, error) = from_bundle(bundle, &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_eq!(wait_ready(worker).0, ANON_RPC_STATUS_OK);
    let (status, entry) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_OK);
    assert_eq!(
        entry,
        serde_json::json!({"level": "info", "args": [
            "config",
            {"bytes": "AQL/"},
            [1.5, "two", null, true],
            {"object": [["$bytes", "x"]]},
            {"undefined": true},
            {"number": "NaN"},
            {"object": [["k", 1.0]]},
        ]})
    );
    anon_rpc_worker_free(worker);

    for config in [
        r#"{"$bytes":"x"}"#,
        r#"{"bytes":"!"}"#,
        r#"{"map":[["k"]]}"#,
    ] {
        let (status, worker, error) = from_bundle(bundle, &format!(r#"{{"config":{config}}}"#));
        assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{config}");
        assert_eq!(
            (worker, &error["code"]),
            (0, &serde_json::json!("unsupported"))
        );
    }

    let failing =
        r#"anonRpcWorker.signalFailed({ code: "unsupported-chain", message: "chain 7" });"#;
    let init = format!(r#"{{"storage_dir":{:?}}}"#, storage_dir());
    let (status, worker, error) = from_bundle(failing, &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (status, error) = wait_ready(worker);
    assert_eq!(status, ANON_RPC_STATUS_INTERNAL_ERROR);
    assert_eq!(
        error,
        serde_json::json!({"code": "internal-error", "message": "chain 7", "worker_code": "unsupported-chain"})
    );
    anon_rpc_worker_free(worker);
}

#[test]
fn a_malformed_expected_worker_hash_is_unsupported() {
    let init = format!(r#"{{"address":"{ADDRESS}","expected_worker_hash":"0x1234"}}"#);
    let (status, _, _, error) = new_worker(&init);
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{error}");
    assert_eq!(
        error["message"],
        "expected_worker_hash must be 0x and 64 hex digits"
    );
}

#[test]
fn a_zero_specifier_chain_id_is_unsupported() {
    let init = format!(r#"{{"address":"{ADDRESS}","specifier_chain_id":0}}"#);
    let (status, _, _, error) = new_worker(&init);
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{error}");
    assert_eq!(
        error["message"],
        "specifier_chain_id must be a positive integer"
    );
}

#[test]
fn a_provider_failure_fails_ready() {
    let (status, _, _, error) = new_worker(r#"{"address":"0x1234"}"#);
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{error}");

    let init = format!(
        r#"{{"address":"{ADDRESS}","storage_dir":{:?}}}"#,
        storage_dir()
    );
    let (status, worker, provider, error) = new_worker(&init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (status, request) = next_request(provider);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{request}");
    let id = request["id"].as_u64().unwrap();
    assert_eq!(
        respond(provider, id + 1, r#"{"result":"0x"}"#).0,
        ANON_RPC_STATUS_UNSUPPORTED
    );
    assert_eq!(
        respond(provider, id, r#"{"error":"rate limited"}"#).0,
        ANON_RPC_STATUS_OK
    );

    let (status, error) = wait_ready(worker);
    assert_eq!(status, ANON_RPC_STATUS_NETWORK_ERROR, "{error}");
    assert_eq!(error["message"], "rate limited");
    assert_eq!(next_request(provider).0, ANON_RPC_STATUS_CLOSED);
    assert_eq!(
        respond(provider, id, r#"{"result":"0x"}"#).0,
        ANON_RPC_STATUS_UNSUPPORTED
    );

    anon_rpc_provider_free(provider);
    anon_rpc_worker_free(worker);
}

#[test]
fn close_during_an_outstanding_provider_request() {
    let init = format!(
        r#"{{"address":"{ADDRESS}","storage_dir":{:?}}}"#,
        storage_dir()
    );
    let (status, worker, provider, error) = new_worker(&init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (status, request) = next_request(provider);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{request}");

    assert_eq!(anon_rpc_worker_close(worker), ANON_RPC_STATUS_OK);
    let (status, error) = wait_ready(worker);
    assert_eq!(status, ANON_RPC_STATUS_CLOSED, "{error}");
    assert_eq!(next_request(provider).0, ANON_RPC_STATUS_CLOSED);
    // A late answer to the abandoned request is accepted and dropped.
    let id = request["id"].as_u64().unwrap();
    assert_eq!(
        respond(provider, id, r#"{"result":"0x"}"#).0,
        ANON_RPC_STATUS_OK
    );

    assert_eq!(anon_rpc_provider_free(provider), ANON_RPC_STATUS_OK);
    assert_eq!(
        anon_rpc_provider_free(provider),
        ANON_RPC_STATUS_INVALID_HANDLE
    );
    anon_rpc_worker_free(worker);
}

#[test]
fn a_provider_answer_that_does_not_parse_fails_the_read() {
    let init = format!(
        r#"{{"address":"{ADDRESS}","storage_dir":{:?}}}"#,
        storage_dir()
    );
    let (status, worker, provider, error) = new_worker(&init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (status, request) = next_request(provider);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{request}");
    let id = request["id"].as_u64().unwrap();
    let (status, error) = respond(provider, id, r#"{"answer": 1}"#);
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{error}");
    let (status, error) = promptly(move || wait_ready(worker));
    assert_eq!(status, ANON_RPC_STATUS_NETWORK_ERROR, "{error}");
    anon_rpc_provider_free(provider);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_failed_fetch_carries_the_workers_code_and_details() {
    let bundle = r#"
(async () => {
  anonRpcWorker.signalReady();
  const call = await anonRpcWorker.acceptCall();
  const error = Object.assign(new Error("exit refused"), { code: "network-error", torKind: "RemoteStreamError", fn() {} });
  call.respond(Promise.reject(error));
})();
"#;
    let init = format!(r#"{{"storage_dir":{:?}}}"#, storage_dir());
    let (status, worker, error) = from_bundle(bundle, &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (status, error) = fetch_buffered(worker, r#"{"head": {"url": "http://x.invalid/"}}"#);
    assert_eq!(status, ANON_RPC_STATUS_NETWORK_ERROR);
    assert_eq!(
        error,
        serde_json::json!({"code": "network-error", "message": "exit refused", "worker_code": "network-error",
            "details": {"map": [["torKind", "RemoteStreamError"]]}})
    );
    anon_rpc_worker_free(worker);
}

#[test]
fn a_buffered_fetch_crosses_whole_with_its_forwarded_entries() {
    let bundle = r#"
(async () => {
  anonRpcWorker.signalReady();
  const call = await anonRpcWorker.acceptCall();
  const init = call.requestInit;
  const seen = [init.method, init.anonOptions.isolationKey, [...init.body].join()];
  const ok = JSON.stringify(seen) === JSON.stringify(["POST", "account-1", "1,2"]);
  call.respond({ status: 201, headers: [["x-a", "1"]], body: new TextEncoder().encode(ok ? "ok" : JSON.stringify(seen)) });
})();
"#;
    let init = format!(r#"{{"storage_dir":{:?}}}"#, storage_dir());
    let (status, worker, error) = from_bundle(bundle, &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let request = r#"{"head": {"method": "post", "url": "http://x.invalid/", "fields": {"map": [["anonOptions", {"map": [["isolationKey", "account-1"]]}]]}}, "body": "AQI="}"#;
    let (status, response) = fetch_buffered(worker, request);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{response}");
    assert_eq!(response["status"], 201);
    assert_eq!(response["url"], "http://x.invalid/");
    assert_eq!(response["headers"], serde_json::json!([["x-a", "1"]]));
    // "ok": the worker saw the normalized method, the key and the bytes.
    assert_eq!(response["body"], "b2s=");
    let (status, error) = fetch_buffered(
        worker,
        r#"{"head": {"url": "http://x.invalid/"}, "body": "***"}"#,
    );
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED);
    assert_eq!(error["message"], "the request body is not base64");
    anon_rpc_worker_free(worker);
}
