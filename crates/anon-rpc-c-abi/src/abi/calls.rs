use super::{
    ANON_RPC_BODY_BYTES, ANON_RPC_BODY_NONE, ANON_RPC_BODY_STREAM, AbiError, AnonRpcBuffer,
    AnonRpcStatus, Arc, Body, Done, Home, Object, Operation, export, handles, host, input, json,
    ptr, put, require, start,
};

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
            let operation = Operation::start(Home::of(&worker), async move {
                worker.ready().await?;
                Ok(Done::Ready)
            });
            start(operation, out_operation);
            Ok(())
        })
    }
}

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
            let operation = Operation::start(Home::of(&worker), async move {
                let entry = worker.accept_log().await?;
                Ok(Done::Log(entry))
            });
            start(operation, out_operation);
            Ok(())
        })
    }
}

/// # Safety
///
/// `head` is null or valid for reads of `head_len` bytes; `body` likewise
/// for `body_len`; `out_operation` is valid for writes;
/// `out_request_body` is valid for writes when `body_kind` is
/// `ANON_RPC_BODY_STREAM` and otherwise null or valid; `out_error` is null
/// or valid for writes.
#[unsafe(no_mangle)]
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
                    (body, Some(Arc::new(writer)))
                }
                _ => return Err(AbiError::unsupported("unknown request body kind").into()),
            };
            let request = json::request(head, request_body)?;
            let failure = writer.as_ref().map(|writer| writer.fetch_failure());
            let home = Home::of(&worker);
            let operation = Operation::start(home.clone(), async move {
                let response = worker.fetch(request).await.inspect_err(|error| {
                    failure.inspect(|failure| failure.set(error));
                })?;
                Ok(Done::Response(response, home))
            });
            if let Some(writer) = writer {
                out_request_body.write(handles::insert(Object::RequestBody(writer)));
            }
            start(operation, out_operation);
            Ok(())
        })
    }
}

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
            let (request, form) = json::buffered_request(input(request, request_len)?)?;
            require(out_operation)?;
            let operation = Operation::start(Home::of(&worker), async move {
                let (parts, body) = worker.fetch(request).await?.into_parts();
                let body = body.bytes().await?;
                Ok(Done::Buffered(parts, body, form))
            });
            start(operation, out_operation);
            Ok(())
        })
    }
}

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
