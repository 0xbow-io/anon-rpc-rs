//! The ABI over local servers, through workers that dial each origin
//! directly. Each server is a thread with a blocking socket, so a test
//! controls exactly when bytes reach the client.

use std::{
    io::{Read as _, Write as _},
    net::{TcpListener, TcpStream},
    ptr, slice,
    sync::mpsc,
    thread,
    time::Duration,
};

use anon_rpc::{AnonRpcWorker, ErrorCode};
use anon_rpc_catalog::ERROR_CODES;
use serde_json::Value;

use crate::{
    RUNTIME,
    abi::*,
    error::status,
    handles::{Object, insert},
};

const PROMPTLY: Duration = Duration::from_secs(5);
const SHORTLY: Duration = Duration::from_millis(100);

fn direct_worker() -> u64 {
    let _runtime = RUNTIME.enter();
    insert(Object::Worker(AnonRpcWorker::direct_for_tests()))
}

fn empty() -> AnonRpcBuffer {
    AnonRpcBuffer {
        ptr: ptr::null_mut(),
        len: 0,
    }
}

/// The JSON in `buffer`, which this frees; `null` for an empty buffer.
fn json(buffer: AnonRpcBuffer) -> Value {
    if buffer.ptr.is_null() {
        return Value::Null;
    }
    // SAFETY: the library returned this buffer.
    let value =
        serde_json::from_slice(unsafe { slice::from_raw_parts(buffer.ptr, buffer.len) }).unwrap();
    unsafe { anon_rpc_buffer_free(buffer) };
    value
}

fn wait(operation: u64) -> (AnonRpcStatus, Value) {
    let mut out = empty();
    let status = unsafe { anon_rpc_operation_wait(operation, &mut out) };
    (status, json(out))
}

fn ready(worker: u64) {
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_worker_ready(worker, &mut operation) },
        ANON_RPC_STATUS_OK
    );
    assert_eq!(wait(operation).0, ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_operation_free(operation), ANON_RPC_STATUS_OK);
}

fn accept_log(worker: u64) -> u64 {
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_worker_accept_log(worker, &mut operation) },
        ANON_RPC_STATUS_OK
    );
    operation
}

/// Start a fetch; returns its status, operation, request body and error.
fn start_fetch(
    worker: u64,
    head: &str,
    kind: u32,
    body: &[u8],
) -> (AnonRpcStatus, u64, u64, Value) {
    let (mut operation, mut writer, mut error) = (0, 0, empty());
    let status = unsafe {
        anon_rpc_worker_fetch(
            worker,
            head.as_ptr(),
            head.len(),
            kind,
            body.as_ptr(),
            body.len(),
            &mut operation,
            &mut writer,
            &mut error,
        )
    };
    (status, operation, writer, json(error))
}

fn fetch(worker: u64, url: &str) -> u64 {
    let (status, operation, _, error) = start_fetch(
        worker,
        &format!(r#"{{"url":"{url}"}}"#),
        ANON_RPC_BODY_NONE,
        &[],
    );
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    operation
}

/// The body handle of a fetch's response.
fn response_body(operation: u64) -> u64 {
    let (status, head) = wait(operation);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{head}");
    head["body"].as_u64().unwrap()
}

fn read(body: u64) -> (AnonRpcStatus, Vec<u8>, Value) {
    let mut buffer = [0; 1024];
    let (mut len, mut error) = (0, empty());
    let status = unsafe {
        anon_rpc_body_read(
            body,
            buffer.as_mut_ptr(),
            buffer.len(),
            &mut len,
            &mut error,
        )
    };
    (status, buffer[..len].to_vec(), json(error))
}

/// A server for one connection, which `respond` handles after the request
/// head is read. Returns the server's port.
fn serve(respond: impl FnOnce(TcpStream) + Send + 'static) -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut head = Vec::new();
        while !head.ends_with(b"\r\n\r\n") {
            let mut byte = [0];
            if stream.read(&mut byte).unwrap() == 0 {
                return;
            }
            head.push(byte[0]);
        }
        respond(stream);
    });
    port
}

/// A server that sends `response`, then holds the connection open until the
/// client closes it.
fn hold(response: &'static [u8]) -> u16 {
    serve(move |mut stream| {
        stream.write_all(response).unwrap();
        while stream.read(&mut [0; 64]).is_ok_and(|n| n > 0) {}
    })
}

const STREAMING: &[u8] = b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n";

/// Run a blocking `call` on a thread of its own, failing the test if it
/// does not return promptly.
fn promptly<T: Send + 'static>(call: impl FnOnce() -> T + Send + 'static) -> T {
    let (result, on_result) = mpsc::channel();
    thread::spawn(move || result.send(call()));
    on_result
        .recv_timeout(PROMPTLY)
        .expect("a blocked call did not return")
}

fn url(port: u16) -> String {
    format!("http://127.0.0.1:{port}/")
}

#[test]
fn statuses_follow_the_specification_codes() {
    let spec =
        std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../SPEC.md")).unwrap();
    let union = spec
        .split_once("export type KpsErrorCode =")
        .and_then(|(_, rest)| rest.split_once(';'))
        .unwrap()
        .0;
    let expected: Vec<&str> = union.split('"').skip(1).step_by(2).collect();
    assert_eq!(ERROR_CODES, &expected[..]);

    let codes = [
        ErrorCode::Cancelled,
        ErrorCode::Closed,
        ErrorCode::Reset,
        ErrorCode::Timeout,
        ErrorCode::NetworkError,
        ErrorCode::ProtocolError,
        ErrorCode::Unsupported,
        ErrorCode::TooLarge,
        ErrorCode::QueueFull,
        ErrorCode::PermissionDenied,
        ErrorCode::InternalError,
    ];
    let spellings: Vec<&str> = codes.iter().map(|code| code.as_str()).collect();
    assert_eq!(ERROR_CODES, &spellings[..]);

    for (i, code) in codes.iter().enumerate() {
        assert_eq!(status(*code), i as AnonRpcStatus + 1);
    }
    assert_eq!(status(ErrorCode::Cancelled), ANON_RPC_STATUS_CANCELLED);
    assert_eq!(status(ErrorCode::Unsupported), ANON_RPC_STATUS_UNSUPPORTED);
    assert_eq!(
        status(ErrorCode::InternalError),
        ANON_RPC_STATUS_INTERNAL_ERROR
    );
}

#[test]
fn unknown_freed_and_mistyped_handles_are_invalid() {
    assert_eq!(anon_rpc_worker_close(0), ANON_RPC_STATUS_INVALID_HANDLE);
    assert_eq!(
        anon_rpc_operation_cancel(u64::MAX),
        ANON_RPC_STATUS_INVALID_HANDLE
    );

    let worker = direct_worker();
    assert_eq!(anon_rpc_body_free(worker), ANON_RPC_STATUS_INVALID_HANDLE);
    assert_eq!(anon_rpc_worker_free(worker), ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_worker_free(worker), ANON_RPC_STATUS_INVALID_HANDLE);
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_worker_ready(worker, &mut operation) },
        ANON_RPC_STATUS_INVALID_HANDLE
    );
}

#[test]
fn a_panic_inside_an_export_returns_internal_error() {
    let worker = direct_worker();
    let mut operation = 0;
    unsafe { anon_rpc_worker_ready(worker, &mut operation) };

    // A blocking wait on a thread that runs a Tokio runtime panics inside
    // the library.
    let mut out = empty();
    let status = tokio::runtime::Builder::new_current_thread()
        .build()
        .unwrap()
        .block_on(async { unsafe { anon_rpc_operation_wait(operation, &mut out) } });
    assert_eq!(status, ANON_RPC_STATUS_INTERNAL_ERROR);
    assert_eq!(json(out)["code"], "internal-error");

    assert_eq!(wait(operation).0, ANON_RPC_STATUS_OK);
    anon_rpc_operation_free(operation);
    anon_rpc_worker_free(worker);
}

#[test]
fn reads_a_streamed_response_before_it_ends() {
    let (rest, on_rest) = mpsc::channel::<()>();
    let port = serve(move |mut stream| {
        stream.write_all(STREAMING).unwrap();
        stream.write_all(b"5\r\nfirst\r\n").unwrap();
        on_rest.recv().unwrap();
        stream.write_all(b"4\r\nrest\r\n0\r\n\r\n").unwrap();
    });
    let worker = direct_worker();
    let operation = fetch(worker, &url(port));
    let body = response_body(operation);
    assert_eq!(anon_rpc_operation_free(operation), ANON_RPC_STATUS_OK);

    // The server sends the rest only after this first chunk is read.
    assert_eq!(read(body).1, b"first");
    rest.send(()).unwrap();
    assert_eq!(read(body).1, b"rest");
    assert_eq!(read(body), (ANON_RPC_STATUS_OK, Vec::new(), Value::Null));

    assert_eq!(anon_rpc_body_free(body), ANON_RPC_STATUS_OK);
    anon_rpc_worker_free(worker);
}

#[test]
fn streams_a_request_body_before_its_producer_finishes() {
    let (arrived, on_arrived) = mpsc::channel();
    let port = serve(move |mut stream| {
        let mut received = Vec::new();
        let mut signalled = false;
        while !received.ends_with(b"0\r\n\r\n") {
            let mut buffer = [0; 256];
            let n = stream.read(&mut buffer).unwrap();
            assert!(n > 0, "the client closed the request early");
            received.extend_from_slice(&buffer[..n]);
            if !signalled && received.windows(5).any(|w| w == b"hello") {
                arrived.send(()).unwrap();
                signalled = true;
            }
        }
        stream
            .write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
            .unwrap();
    });
    let worker = direct_worker();
    let head = format!(r#"{{"method":"POST","url":"{}"}}"#, url(port));
    let (status, operation, writer, error) = start_fetch(worker, &head, ANON_RPC_BODY_STREAM, &[]);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_ne!(writer, 0);

    let hello = b"hello";
    let mut error = empty();
    let status =
        unsafe { anon_rpc_request_body_write(writer, hello.as_ptr(), hello.len(), &mut error) };
    assert_eq!(status, ANON_RPC_STATUS_OK, "{}", json(error));
    // The server has the first bytes while the body is still open.
    on_arrived.recv_timeout(PROMPTLY).unwrap();

    assert_eq!(anon_rpc_request_body_finish(writer), ANON_RPC_STATUS_OK);
    let (status, head) = wait(operation);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{head}");
    assert_eq!(head["status"], 200);

    anon_rpc_request_body_free(writer);
    anon_rpc_body_free(head["body"].as_u64().unwrap());
    anon_rpc_operation_free(operation);
    anon_rpc_worker_free(worker);
}

#[test]
fn cancel_from_another_thread_wakes_a_blocked_wait_and_read() {
    let worker = direct_worker();

    let operation = fetch(worker, &url(hold(b"")));
    let canceller = thread::spawn(move || {
        thread::sleep(SHORTLY);
        anon_rpc_operation_cancel(operation)
    });
    let (status, error) = promptly(move || wait(operation));
    assert_eq!(status, ANON_RPC_STATUS_CANCELLED);
    assert_eq!(error["code"], "cancelled");
    assert_eq!(canceller.join().unwrap(), ANON_RPC_STATUS_OK);

    let streaming = fetch(worker, &url(hold(STREAMING)));
    let body = response_body(streaming);
    let canceller = thread::spawn(move || {
        thread::sleep(SHORTLY);
        anon_rpc_body_cancel(body)
    });
    let (status, _, error) = promptly(move || read(body));
    assert_eq!(status, ANON_RPC_STATUS_CANCELLED);
    assert_eq!(error["code"], "cancelled");
    assert_eq!(canceller.join().unwrap(), ANON_RPC_STATUS_OK);

    for handle in [operation, streaming] {
        anon_rpc_operation_free(handle);
    }
    anon_rpc_body_free(body);
    anon_rpc_worker_free(worker);
}

#[test]
fn close_fails_in_flight_operations_and_unread_bodies() {
    let worker = direct_worker();
    let pending = fetch(worker, &url(hold(b"")));
    let streaming = fetch(worker, &url(hold(STREAMING)));
    let body = response_body(streaming);
    let reader = thread::spawn(move || promptly(move || read(body)));

    let closer = thread::spawn(move || {
        thread::sleep(SHORTLY);
        anon_rpc_worker_close(worker)
    });
    let (status, error) = promptly(move || wait(pending));
    assert_eq!(status, ANON_RPC_STATUS_CLOSED, "{error}");
    assert_eq!(error["code"], "closed");
    let (status, _, error) = reader.join().unwrap();
    assert_eq!(status, ANON_RPC_STATUS_CLOSED, "{error}");
    assert_eq!(closer.join().unwrap(), ANON_RPC_STATUS_OK);

    // A fetch after close fails too.
    let (status, error) = wait(fetch(worker, "http://127.0.0.1:1/"));
    assert_eq!(status, ANON_RPC_STATUS_CLOSED, "{error}");

    for handle in [pending, streaming] {
        anon_rpc_operation_free(handle);
    }
    anon_rpc_body_free(body);
    anon_rpc_worker_free(worker);
}

#[test]
fn accepts_logs_in_order_and_drains_them_after_close() {
    let worker = direct_worker();
    ready(worker);
    let (status, entry) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_OK);
    assert_eq!(
        entry,
        serde_json::json!({"level": "info", "args": ["Tor is ready"]})
    );

    // A cancelled take consumes nothing.
    let cancelled = accept_log(worker);
    let canceller = thread::spawn(move || {
        thread::sleep(SHORTLY);
        anon_rpc_operation_cancel(cancelled)
    });
    assert_eq!(
        promptly(move || wait(cancelled)).0,
        ANON_RPC_STATUS_CANCELLED
    );
    canceller.join().unwrap();

    anon_rpc_worker_close(worker);
    let (status, entry) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_OK);
    assert_eq!(entry["args"][0], "worker closed");
    let (status, error) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_CLOSED);
    assert_eq!(error["code"], "closed");

    anon_rpc_worker_free(worker);
}

#[test]
fn malformed_json_fails_without_echoing_its_content() {
    const SECRET: &str = "s3cr3t-a91f";
    let worker = direct_worker();
    let heads = [
        format!(r#"{{"url":"http://127.0.0.1:1/","token":"{SECRET}"}}"#),
        format!(r#"{{"url":"http://127.0.0.1:1/","headers":[["authorization","{SECRET}","x"]]}}"#),
        format!(r#"{{"url":"{SECRET}"#),
        format!(r#"{{"url":"not a url {SECRET}"}}"#),
    ];
    for head in heads {
        let (status, operation, _, error) = start_fetch(worker, &head, ANON_RPC_BODY_NONE, &[]);
        assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{head}");
        assert_eq!(operation, 0);
        assert_eq!(error["code"], "unsupported");
        assert!(!error.to_string().contains(SECRET), "{error}");
    }

    let config = format!(r#"{{"state_dir":"/tmp","secret":"{SECRET}"}}"#);
    let (mut created, mut error) = (0, empty());
    let status =
        unsafe { anon_rpc_worker_tor(config.as_ptr(), config.len(), &mut created, &mut error) };
    let error = json(error);
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED);
    assert!(!error.to_string().contains(SECRET), "{error}");

    anon_rpc_worker_free(worker);
}

const PASSTHROUGH: &str = include_str!("../../anon-rpc/src/tests/fixtures/passthrough-worker.js");
const ADDRESS: &str = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";

fn storage_dir() -> String {
    std::env::temp_dir()
        .join("anon-rpc-c-abi-tests")
        .display()
        .to_string()
}

/// A server for one request that answers 200 with `body`.
fn respond_with(body: &'static [u8]) -> u16 {
    serve(move |mut stream| {
        let head = format!("HTTP/1.1 200 OK\r\ncontent-length: {}\r\n\r\n", body.len());
        stream.write_all(head.as_bytes()).unwrap();
        stream.write_all(body).unwrap();
    })
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The ABI encoding of a `string[]` return.
fn abi_strings(strings: &[String]) -> Vec<u8> {
    let word = |n: usize| {
        let mut word = [0; 32];
        word[24..].copy_from_slice(&(n as u64).to_be_bytes());
        word
    };
    let mut out = word(32).to_vec();
    out.extend(word(strings.len()));
    let mut bodies = Vec::new();
    for s in strings {
        out.extend(word(strings.len() * 32 + bodies.len()));
        bodies.extend(word(s.len()));
        bodies.extend(s.as_bytes());
        bodies.resize(bodies.len().div_ceil(32) * 32, 0);
    }
    out.extend(bodies);
    out
}

fn new_worker(init: &str) -> (AnonRpcStatus, u64, u64, Value) {
    let (mut worker, mut provider, mut error) = (0, 0, empty());
    let status = unsafe {
        anon_rpc_worker_new(
            init.as_ptr(),
            init.len(),
            &mut worker,
            &mut provider,
            &mut error,
        )
    };
    (status, worker, provider, json(error))
}

fn from_bundle(bundle: &str, init: &str) -> (AnonRpcStatus, u64, Value) {
    let (mut worker, mut error) = (0, empty());
    let status = unsafe {
        anon_rpc_worker_from_bundle(
            bundle.as_ptr(),
            bundle.len(),
            init.as_ptr(),
            init.len(),
            &mut worker,
            &mut error,
        )
    };
    (status, worker, json(error))
}

/// Wait for the provider's next request.
fn next_request(provider: u64) -> (AnonRpcStatus, Value) {
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_provider_next(provider, &mut operation) },
        ANON_RPC_STATUS_OK
    );
    let outcome = promptly(move || wait(operation));
    anon_rpc_operation_free(operation);
    outcome
}

fn respond(provider: u64, id: u64, response: &str) -> (AnonRpcStatus, Value) {
    let mut error = empty();
    let status = unsafe {
        anon_rpc_provider_respond(provider, id, response.as_ptr(), response.len(), &mut error)
    };
    (status, json(error))
}

fn wait_ready(worker: u64) -> (AnonRpcStatus, Value) {
    let mut operation = 0;
    unsafe { anon_rpc_worker_ready(worker, &mut operation) };
    let outcome = promptly(move || wait(operation));
    anon_rpc_operation_free(operation);
    outcome
}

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

/// A JSON-RPC endpoint for one request: reads the request's body, then
/// answers 200 with `reply`.
fn fetch_buffered(worker: u64, request: &str) -> (AnonRpcStatus, Value) {
    let (mut operation, mut error) = (0, empty());
    let status = unsafe {
        anon_rpc_worker_fetch_buffered(
            worker,
            request.as_ptr(),
            request.len(),
            &mut operation,
            &mut error,
        )
    };
    if status != ANON_RPC_STATUS_OK {
        return (status, json(error));
    }
    let outcome = promptly(move || wait(operation));
    anon_rpc_operation_free(operation);
    outcome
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

fn json_rpc(reply: &'static [u8]) -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut request = Vec::new();
        let mut byte = [0];
        while !request.ends_with(b"\r\n\r\n") && stream.read(&mut byte).unwrap() == 1 {
            request.push(byte[0]);
        }
        let head = String::from_utf8_lossy(&request).to_ascii_lowercase();
        let length: usize = head
            .split_once("content-length: ")
            .and_then(|(_, rest)| rest.split("\r\n").next())
            .map_or(0, |n| n.parse().unwrap());
        stream.read_exact(&mut vec![0; length]).unwrap();
        let head = format!("HTTP/1.1 200 OK\r\ncontent-length: {}\r\n\r\n", reply.len());
        stream.write_all(head.as_bytes()).unwrap();
        stream.write_all(reply).unwrap();
    });
    port
}

fn http_provider(url: &str) -> u64 {
    let init = format!(r#"{{"url": "{url}"}}"#);
    let (mut provider, mut error) = (0, empty());
    let status =
        unsafe { anon_rpc_http_provider_new(init.as_ptr(), init.len(), &mut provider, &mut error) };
    assert_eq!((status, json(error)), (ANON_RPC_STATUS_OK, Value::Null));
    provider
}

fn http_request(provider: u64, call: &str) -> (AnonRpcStatus, Value) {
    let (mut operation, mut error) = (0, empty());
    let status = unsafe {
        anon_rpc_http_provider_request(
            provider,
            call.as_ptr(),
            call.len(),
            &mut operation,
            &mut error,
        )
    };
    assert_eq!((status, json(error)), (ANON_RPC_STATUS_OK, Value::Null));
    let outcome = promptly(move || wait(operation));
    anon_rpc_operation_free(operation);
    outcome
}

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
            &mut operation,
            &mut error,
        )
    };
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED);
    assert_eq!(json(error)["code"], "unsupported");
    anon_rpc_http_provider_free(provider);
}

/// Start a replacing worker or a pool through `create`; returns its status,
/// handle, provider and error.
fn start_create(
    create: unsafe extern "C" fn(
        *const u8,
        usize,
        *const u8,
        usize,
        *mut u64,
        *mut u64,
        *mut AnonRpcBuffer,
    ) -> AnonRpcStatus,
    bundle: &str,
    init: &str,
) -> (AnonRpcStatus, u64, u64, Value) {
    let (mut handle, mut provider, mut error) = (0, 0, empty());
    let status = unsafe {
        create(
            bundle.as_ptr(),
            bundle.len(),
            init.as_ptr(),
            init.len(),
            &mut handle,
            &mut provider,
            &mut error,
        )
    };
    (status, handle, provider, json(error))
}

fn bundle_start() -> String {
    format!(
        r#"{{"bundle":{{"storage_dir":{:?},"allow_private_networks":true}}}}"#,
        storage_dir()
    )
}

fn pool_group(pool: u64, group: &str) -> (AnonRpcStatus, u64, Value) {
    let (mut worker, mut error) = (0, empty());
    let status =
        unsafe { anon_rpc_pool_group(pool, group.as_ptr(), group.len(), &mut worker, &mut error) };
    (status, worker, json(error))
}

/// A fetch's status and response body, or its error.
fn fetch_text(worker: u64, url: &str) -> (AnonRpcStatus, Value) {
    let operation = fetch(worker, url);
    let (status, head) = promptly(move || wait(operation));
    anon_rpc_operation_free(operation);
    if status != ANON_RPC_STATUS_OK {
        return (status, head);
    }
    let body = head["body"].as_u64().unwrap();
    let text = String::from_utf8(read(body).1).unwrap();
    anon_rpc_body_free(body);
    (status, Value::String(text))
}

#[test]
fn a_replacing_worker_answers_after_a_failed_call() {
    let init = format!(r#"{{"start":{},"call_timeout_ms":5000}}"#, bundle_start());
    let (status, worker, provider, error) =
        start_create(anon_rpc_worker_replacing, PASSTHROUGH, &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_eq!(
        provider, 0,
        "only a specifier start reads through a provider"
    );

    // Nothing listens on a port just freed, so the first call fails.
    let refused = TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    assert_ne!(fetch_text(worker, &url(refused)).0, ANON_RPC_STATUS_OK);
    let (status, text) = fetch_text(worker, &url(respond_with(b"ok")));
    assert_eq!((status, text), (ANON_RPC_STATUS_OK, Value::from("ok")));

    let (status, error) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{error}");
    assert_eq!(anon_rpc_worker_free(worker), ANON_RPC_STATUS_OK);
}

#[test]
fn a_replacing_specifier_worker_reads_through_one_provider_until_it_is_freed() {
    let init = format!(r#"{{"start":{{"specifier":{{"address":"{ADDRESS}"}}}}}}"#);
    let (status, worker, provider, error) = start_create(anon_rpc_worker_replacing, "", &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_ne!(provider, 0);
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_worker_ready(worker, &mut operation) },
        ANON_RPC_STATUS_OK
    );
    let (status, request) = next_request(provider);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{request}");
    assert_eq!(request["method"], "eth_call");

    anon_rpc_worker_free(worker);
    assert_eq!(promptly(move || wait(operation)).0, ANON_RPC_STATUS_CLOSED);
    assert_eq!(next_request(provider).0, ANON_RPC_STATUS_CLOSED);
    anon_rpc_operation_free(operation);
    anon_rpc_provider_free(provider);
}

#[test]
fn a_start_names_exactly_one_form_and_takes_bundle_bytes_only_for_a_bundle() {
    for (bundle, start) in [
        ("", r#"{}"#),
        ("", r#"{"tor":{},"bundle":{}}"#),
        (PASSTHROUGH, r#"{"tor":{}}"#),
    ] {
        let init = format!(r#"{{"start":{start}}}"#);
        let (status, worker, provider, error) =
            start_create(anon_rpc_worker_replacing, bundle, &init);
        assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{start}: {error}");
        assert_eq!((worker, provider), (0, 0));
    }
}

#[test]
fn a_pool_gives_each_key_one_group_and_closes_them_all() {
    let init = format!(r#"{{"start":{},"max_workers":2}}"#, bundle_start());
    let (status, pool, provider, error) = start_create(anon_rpc_pool_new, PASSTHROUGH, &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_eq!(provider, 0);

    let (status, a, error) = pool_group(pool, r#"{"key":"a"}"#);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (status, again, _) = pool_group(pool, r#"{"key":"a","idle_close_ms":60000}"#);
    assert_eq!(status, ANON_RPC_STATUS_OK);
    assert_ne!(a, again, "each call returns a handle of its own");
    let (status, text) = fetch_text(a, &url(respond_with(b"ok")));
    assert_eq!((status, text), (ANON_RPC_STATUS_OK, Value::from("ok")));

    // Freeing a group's handles leaves the group open.
    anon_rpc_worker_free(a);
    let (status, text) = fetch_text(again, &url(respond_with(b"ok")));
    assert_eq!((status, text), (ANON_RPC_STATUS_OK, Value::from("ok")));

    assert_eq!(anon_rpc_pool_close(pool), ANON_RPC_STATUS_OK);
    assert_eq!(
        fetch_text(again, &url(respond_with(b"ok"))).0,
        ANON_RPC_STATUS_CLOSED
    );
    let (status, worker, error) = pool_group(pool, r#"{"key":"b"}"#);
    assert_eq!((status, worker), (ANON_RPC_STATUS_CLOSED, 0), "{error}");
    assert_eq!(anon_rpc_pool_free(pool), ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_pool_free(pool), ANON_RPC_STATUS_INVALID_HANDLE);
    anon_rpc_worker_free(again);
}

#[test]
fn a_pool_refuses_a_budget_it_cannot_keep() {
    for budget in [r#""max_workers":0"#, r#""max_workers":1,"spare":2"#] {
        let init = format!(r#"{{"start":{{"tor":{{}}}},{budget}}}"#);
        let (status, pool, _, error) = start_create(anon_rpc_pool_new, "", &init);
        assert_eq!(
            (status, pool),
            (ANON_RPC_STATUS_UNSUPPORTED, 0),
            "{budget}: {error}"
        );
    }
    let worker = direct_worker();
    let (status, _, _) = pool_group(worker, r#"{"key":"a"}"#);
    assert_eq!(status, ANON_RPC_STATUS_INVALID_HANDLE);
    anon_rpc_worker_free(worker);
}
