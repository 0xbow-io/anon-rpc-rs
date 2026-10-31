//! A worker's calls: ready, logs, fetches, and closing.

#[allow(clippy::wildcard_imports)]
use super::*;

/// Start waiting for the worker to be ready. `*out_operation` receives an
/// operation handle whose result is `null`; the caller frees it with
/// `anon_rpc_operation_free`. Safe from any thread.
///
/// # Safety
///
/// `out_operation` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_ready(
    worker: u64,
    out_operation: *mut u64,
) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            let worker = handles::get(worker, handles::worker)?;
            require(out_operation)?;
            let operation = Operation::start(async move {
                worker.ready().await?;
                Ok(Done::Ready)
            });
            start(operation, out_operation)
        })
    }
}

/// Start taking the worker's next log entry. `*out_operation` receives an
/// operation handle whose result is `{"level": ..., "args": [...]}`; the
/// caller frees it with `anon_rpc_operation_free`. An argument's strings,
/// numbers, booleans, `null`, and arrays stand for themselves, and its
/// objects are tags: `{"undefined": true}`, `{"number": "NaN"}` (or
/// `"Infinity"`, `"-Infinity"`), `{"bytes": base64}` and `{"object":
/// [[key, value], ...]}`. An embedded worker writes the arguments and
/// messages, so they can contain request content. Canceling the operation
/// before it finishes consumes no entry. After the worker closes, retained
/// entries are still delivered, then the operation fails with `closed`.
/// Safe from any thread.
///
/// # Safety
///
/// `out_operation` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_accept_log(
    worker: u64,
    out_operation: *mut u64,
) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            let worker = handles::get(worker, handles::worker)?;
            require(out_operation)?;
            let operation = Operation::start(async move {
                let entry = worker.accept_log().await?;
                Ok(Done::Log(entry))
            });
            start(operation, out_operation)
        })
    }
}

/// Start a fetch. `head` is `head_len` bytes of JSON: `{"method": "GET",
/// "url": ..., "headers": [[name, value], ...], "redirect": "follow",
/// "fields": {"map": [[name, value], ...]}}`, where only `url` is required
/// and `redirect` is `follow`, `manual` or `error`. `fields` are the
/// forwarded entries of the specification's §9.1, each value written as a
/// worker config value is; a name §9.1 models fails the call with
/// `unsupported`. A Tor worker reads `anonOptions.isolationKey` (§9.3), a
/// string of 1 to 256 bytes, and calls with different keys share no circuit,
/// connection or TLS session.
///
/// `body_kind` is one of the `ANON_RPC_BODY_*` constants. For
/// `ANON_RPC_BODY_BYTES` the library copies `body_len` bytes from `body`.
/// For `ANON_RPC_BODY_STREAM`, `*out_request_body` receives a request body
/// handle that the caller writes, finishes and frees; otherwise it receives
/// 0 and may be null.
///
/// `*out_operation` receives an operation handle whose result is the
/// response head, `{"status": 200, "headers": [[name, value], ...], "url":
/// ..., "body": <body handle>}`, when the headers arrive. The caller frees
/// the operation with `anon_rpc_operation_free`, which cancels it if it has
/// not finished, and owns the body handle, which outlives the operation.
/// Safe from any thread.
///
/// # Safety
///
/// `head` is null or valid for reads of `head_len` bytes; `body` likewise
/// for `body_len`; `out_operation` is valid for writes;
/// `out_request_body` is valid for writes when `body_kind` is
/// `ANON_RPC_BODY_STREAM` and otherwise null or valid; `out_error` is null
/// or valid for writes.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn anon_rpc_worker_fetch(
    worker: u64,
    head: *const u8,
    head_len: usize,
    body_kind: u32,
    body: *const u8,
    body_len: usize,
    out_operation: *mut u64,
    out_request_body: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            put(out_request_body, 0);
            let worker = handles::get(worker, handles::worker)?;
            let head = input(head, head_len)?;
            require(out_operation)?;
            let (request_body, writer) = match body_kind {
                ANON_RPC_BODY_NONE => (Body::empty(), None),
                ANON_RPC_BODY_BYTES => (Body::from(input(body, body_len)?.to_vec()), None),
                ANON_RPC_BODY_STREAM => {
                    require(out_request_body)?;
                    let (writer, body) = host::RequestBody::new();
                    (body, Some(Arc::new(RequestBody(writer))))
                }
                _ => return Err(AbiError::unsupported("unknown request body kind").into()),
            };
            let request = json::request(head, request_body)?;
            let failure = writer.as_ref().map(|writer| writer.0.fetch_failure());
            let operation = Operation::start(async move {
                let response = worker.fetch(request).await.inspect_err(|error| {
                    failure.inspect(|failure| failure.set(error));
                })?;
                Ok(Done::Response(response))
            });
            if let Some(writer) = writer {
                out_request_body.write(handles::insert(Object::RequestBody(writer)));
            }
            start(operation, out_operation)
        })
    }
}

/// Start a fetch whose request and response cross whole, for a host that
/// cannot stream them, such as the React Native module. `request` is
/// `request_len` bytes of JSON: `{"head": <head>, "body": base64}`, where
/// `head` is the head `anon_rpc_worker_fetch` takes and `body` may be absent.
/// A body that is not base64 fails with `unsupported`.
///
/// `*out_operation` receives an operation handle whose result is the whole
/// response, `{"status": 200, "headers": [[name, value], ...], "url": ...,
/// "body": base64}`, after its body arrives. The caller frees the
/// operation with `anon_rpc_operation_free`, which cancels it if it has not
/// finished. Safe from any thread.
///
/// # Safety
///
/// `request` is null or valid for reads of `request_len` bytes;
/// `out_operation` is valid for writes; `out_error` is null or valid for
/// writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_fetch_buffered(
    worker: u64,
    request: *const u8,
    request_len: usize,
    out_operation: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let worker = handles::get(worker, handles::worker)?;
            let request = json::buffered_request(input(request, request_len)?)?;
            require(out_operation)?;
            let operation = Operation::start(async move {
                let (parts, body) = worker.fetch(request).await?.into_parts();
                let body = body.collect().await?.to_bytes();
                Ok(Done::Buffered(parts, body))
            });
            start(operation, out_operation)
        })
    }
}

/// Close the worker: no new fetches are admitted, and in-flight operations
/// and unread bodies fail with `closed`. The handle stays valid, so that
/// retained log entries can still be taken, until `anon_rpc_worker_free`.
/// Closing twice has no further effect. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_worker_close(worker: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::get(worker, handles::worker)?.close();
            Ok(())
        })
    }
}

/// Close the worker and free its handle. Operations and bodies keep their
/// handles, and fail with `closed`. Freeing the handle of a pool's group
/// leaves the group open, for the pool's other handles to it; only
/// `anon_rpc_worker_close` or closing the pool closes it. Safe from any
/// thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_worker_free(worker: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            let (worker, group) = handles::remove(worker, handles::worker_or_group)?;
            if !group {
                worker.close();
            }
            Ok(())
        })
    }
}
