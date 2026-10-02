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
use serde_json::Value;

use crate::{
    RUNTIME,
    abi::*,
    error::{error_codes, status},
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
    let codes: Vec<&str> = error_codes().iter().map(|code| code.as_str()).collect();
    assert_eq!(codes, expected);

    for (i, code) in error_codes().iter().enumerate() {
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
