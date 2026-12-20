use std::{
    fmt::Write as _,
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
    let status = unsafe { anon_rpc_operation_wait(operation, &raw mut out) };
    (status, json(out))
}

fn ready(worker: u64) {
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_worker_ready(worker, &raw mut operation) },
        ANON_RPC_STATUS_OK
    );
    assert_eq!(wait(operation).0, ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_operation_free(operation), ANON_RPC_STATUS_OK);
}

fn accept_log(worker: u64) -> u64 {
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_worker_accept_log(worker, &raw mut operation) },
        ANON_RPC_STATUS_OK
    );
    operation
}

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
            &raw mut operation,
            &raw mut writer,
            &raw mut error,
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
            &raw mut len,
            &raw mut error,
        )
    };
    (status, buffer[..len].to_vec(), json(error))
}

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

fn hold(response: &'static [u8]) -> u16 {
    serve(move |mut stream| {
        stream.write_all(response).unwrap();
        while stream.read(&mut [0; 64]).is_ok_and(|n| n > 0) {}
    })
}

const STREAMING: &[u8] = b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n";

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

const PASSTHROUGH: &str =
    include_str!("../../../anon-rpc/src/tests/fixtures/passthrough-worker.js");
const ADDRESS: &str = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";

fn storage_dir() -> String {
    std::env::temp_dir()
        .join("anon-rpc-c-abi-tests")
        .display()
        .to_string()
}

fn respond_with(body: &'static [u8]) -> u16 {
    serve(move |mut stream| {
        let head = format!("HTTP/1.1 200 OK\r\ncontent-length: {}\r\n\r\n", body.len());
        stream.write_all(head.as_bytes()).unwrap();
        stream.write_all(body).unwrap();
    })
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut out, b| {
        let _ = write!(out, "{b:02x}");
        out
    })
}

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
            &raw mut worker,
            &raw mut provider,
            &raw mut error,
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
            &raw mut worker,
            &raw mut error,
        )
    };
    (status, worker, json(error))
}

fn next_request(provider: u64) -> (AnonRpcStatus, Value) {
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_provider_next(provider, &raw mut operation) },
        ANON_RPC_STATUS_OK
    );
    let outcome = promptly(move || wait(operation));
    anon_rpc_operation_free(operation);
    outcome
}

fn respond(provider: u64, id: u64, response: &str) -> (AnonRpcStatus, Value) {
    let mut error = empty();
    let status = unsafe {
        anon_rpc_provider_respond(
            provider,
            id,
            response.as_ptr(),
            response.len(),
            &raw mut error,
        )
    };
    (status, json(error))
}

fn wait_ready(worker: u64) -> (AnonRpcStatus, Value) {
    let mut operation = 0;
    unsafe { anon_rpc_worker_ready(worker, &raw mut operation) };
    let outcome = promptly(move || wait(operation));
    anon_rpc_operation_free(operation);
    outcome
}

fn fetch_buffered(worker: u64, request: &str) -> (AnonRpcStatus, Value) {
    let (mut operation, mut error) = (0, empty());
    let status = unsafe {
        anon_rpc_worker_fetch_buffered(
            worker,
            request.as_ptr(),
            request.len(),
            &raw mut operation,
            &raw mut error,
        )
    };
    if status != ANON_RPC_STATUS_OK {
        return (status, json(error));
    }
    let outcome = promptly(move || wait(operation));
    anon_rpc_operation_free(operation);
    outcome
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
    let status = unsafe {
        anon_rpc_http_provider_new(init.as_ptr(), init.len(), &raw mut provider, &raw mut error)
    };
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
            &raw mut operation,
            &raw mut error,
        )
    };
    assert_eq!((status, json(error)), (ANON_RPC_STATUS_OK, Value::Null));
    let outcome = promptly(move || wait(operation));
    anon_rpc_operation_free(operation);
    outcome
}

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
            &raw mut handle,
            &raw mut provider,
            &raw mut error,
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
    let status = unsafe {
        anon_rpc_pool_group(
            pool,
            group.as_ptr(),
            group.len(),
            &raw mut worker,
            &raw mut error,
        )
    };
    (status, worker, json(error))
}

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

mod checks;
mod constructors;
mod handles;
mod http_provider;
mod pools;
mod streaming;
