use super::{
    AbiError, AnonRpcBuffer, AnonRpcStatus, AssertUnwindSafe, catch_unwind, export, handles, input,
    operation, operation::ResponseBody, ptr, put, require,
};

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
            let result = operation::wait(operation)?;
            put(out_json, AnonRpcBuffer::new(result));
            Ok(())
        })
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_operation_cancel(operation: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::with(operation, |object| {
                handles::operation(object).map(|operation| operation.cancel())
            })?;
            Ok(())
        })
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_operation_free(operation: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(operation, handles::owned_operation)?.cancel();
            Ok(())
        })
    }
}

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
            require(out_len)?;
            if buffer.is_null() || capacity == 0 {
                return Err(
                    AbiError::unsupported("a read needs a buffer of at least one byte").into(),
                );
            }
            let n = operation::read(body, buffer, capacity)?;
            out_len.write(n);
            Ok(())
        })
    }
}

/// # Safety
///
/// `buffer` is valid for writes of `capacity` bytes, which must be at least
/// 1; `out_len` and `out_ready` are valid for writes; `out_error` is null or
/// valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_body_try_read(
    body: u64,
    buffer: *mut u8,
    capacity: usize,
    out_len: *mut usize,
    out_ready: *mut u32,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            put(out_len, 0);
            put(out_ready, 0);
            require(out_len)?;
            require(out_ready)?;
            if buffer.is_null() || capacity == 0 {
                return Err(
                    AbiError::unsupported("a read needs a buffer of at least one byte").into(),
                );
            }
            if let Some(n) = operation::try_read(body, buffer, capacity)? {
                out_len.write(n);
                out_ready.write(1);
            }
            Ok(())
        })
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_body_cancel(body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::with(body, |object| {
                handles::body(object).map(ResponseBody::cancel)
            })?;
            Ok(())
        })
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_body_free(body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(body, handles::owned_body)?.cancel();
            Ok(())
        })
    }
}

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
            let data = input(data, len)?.to_vec();
            crate::block_on(writer.write(data)).map_err(AbiError::from)?;
            Ok(())
        })
    }
}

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

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_request_body_free(request_body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(request_body, handles::owned_request_body)?.abandon();
            Ok(())
        })
    }
}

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
