//! Operations, response and request bodies, and buffers.

#[allow(clippy::wildcard_imports)]
use super::*;

/// Block until the operation finishes, then return its JSON result in
/// `*out_json` on success, or the error JSON `{"code": ..., "message":
/// ...}` with a §12 status on failure. The error JSON of a worker's own
/// failure also carries the code it failed with as `"worker_code"`, and a
/// failure with details (§8), such as `torKind`, carries them as
/// `"details"`, a tagged plain object. Waiting again returns the same result. The caller frees the buffer with
/// `anon_rpc_buffer_free`.
///
/// Blocks the calling thread, which must not be running an asynchronous
/// runtime's tasks. Any number of threads can wait at once.
///
/// # Safety
///
/// `out_json` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_operation_wait(
    operation: u64,
    out_json: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_json, || {
            let result = handles::get(operation, handles::operation)?.wait()?;
            put(out_json, AnonRpcBuffer::new(result));
            Ok(())
        })
    }
}

/// Cancel the operation unless it has finished: a blocked or later wait
/// fails with `cancelled`, and a fetch's transfer ends. Safe from any
/// thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_operation_cancel(operation: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::get(operation, handles::operation)?.cancel();
            Ok(())
        })
    }
}

/// Free the operation handle, canceling the operation unless it has
/// finished. A response body handle already returned stays valid. Safe from
/// any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_operation_free(operation: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(operation, handles::operation)?.cancel();
            Ok(())
        })
    }
}

/// Block until response bytes arrive, then copy up to `capacity` of them to
/// `buffer` and store their count in `*out_len`. A count of 0 marks the end
/// of the body. A failed transfer returns its §12 status and error JSON in
/// `*out_error`, and so does every later read.
///
/// Blocks the calling thread, which must not be running an asynchronous
/// runtime's tasks. Concurrent reads of one body take turns.
///
/// # Safety
///
/// `buffer` is valid for writes of `capacity` bytes, which must be at least
/// 1; `out_len` is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_body_read(
    body: u64,
    buffer: *mut u8,
    capacity: usize,
    out_len: *mut usize,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            put(out_len, 0);
            let body = handles::get(body, handles::body)?;
            require(out_len)?;
            if buffer.is_null() || capacity == 0 {
                return Err(
                    AbiError::unsupported("a read needs a buffer of at least one byte").into(),
                );
            }
            let n = body.read(buffer, capacity)?;
            out_len.write(n);
            Ok(())
        })
    }
}

/// Cancel the body's transfer: a blocked or later read fails with
/// `cancelled`. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_body_cancel(body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::get(body, handles::body)?.cancel();
            Ok(())
        })
    }
}

/// Free the body handle, canceling a transfer that has not ended. Safe
/// from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_body_free(body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(body, handles::body)?.cancel();
            Ok(())
        })
    }
}

/// Block until the request takes `len` bytes from `data`. The bytes are
/// copied. Fails after the fetch has ended, with the fetch's error or
/// `cancelled`, and with `unsupported` after
/// `anon_rpc_request_body_finish`.
///
/// Blocks the calling thread, which must not be running an asynchronous
/// runtime's tasks. Write from one thread at a time.
///
/// # Safety
///
/// `data` is null or valid for reads of `len` bytes; `out_error` is null or
/// valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_request_body_write(
    request_body: u64,
    data: *const u8,
    len: usize,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let writer = handles::get(request_body, handles::request_body)?;
            writer.write(input(data, len)?)?;
            Ok(())
        })
    }
}

/// End the request body. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_request_body_finish(request_body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::get(request_body, handles::request_body)?.finish();
            Ok(())
        })
    }
}

/// Free the request body handle. An unfinished body ends in an error,
/// which fails its fetch. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_request_body_free(request_body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(request_body, handles::request_body)?.abandon();
            Ok(())
        })
    }
}

/// Free a buffer the library returned. An empty buffer is ignored. Safe
/// from any thread.
///
/// # Safety
///
/// `buffer` came from this library and has not been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_buffer_free(buffer: AnonRpcBuffer) {
    if buffer.ptr.is_null() {
        return;
    }
    // SAFETY: the caller's contract; `AnonRpcBuffer::new` leaked a boxed
    // slice of exactly `len` bytes.
    let bytes = unsafe { Box::from_raw(ptr::slice_from_raw_parts_mut(buffer.ptr, buffer.len)) };
    let _ = catch_unwind(AssertUnwindSafe(|| drop(bytes)));
}
