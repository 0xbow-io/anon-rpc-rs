use super::*;

/// # Safety
///
/// `out_operation` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_provider_next(
    provider: u64,
    out_operation: *mut u64,
) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            require(out_operation)?;
            let next = handles::with(provider, |object| {
                handles::provider(object).map(|reader| reader.next(provider))
            })??;
            let operation = Operation::start(next);
            start(operation, out_operation);
            Ok(())
        })
    }
}

/// # Safety
///
/// `response` is null or valid for reads of `response_len` bytes;
/// `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_provider_respond(
    provider: u64,
    id: u64,
    response: *const u8,
    response_len: usize,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let response = json::provider_response(input(response, response_len)?);
            let (result, refused) = match response {
                Ok(result) => (result, None),
                Err(error) => (Err(invalid_provider_response()), Some(error)),
            };
            handles::with(provider, |object| {
                handles::provider(object).map(|provider| provider.respond(id, result))
            })??;
            refused.map_or(Ok(()), |error| Err(error.into()))
        })
    }
}

fn invalid_provider_response() -> anon_rpc::Error {
    anon_rpc::Error::provider("invalid provider response")
}

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_provider_free(provider: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(provider, handles::owned_provider)?.free();
            Ok(())
        })
    }
}

/// # Safety
///
/// `init` is null or valid for reads of `init_len` bytes; `out_provider`
/// is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_http_provider_new(
    init: *const u8,
    init_len: usize,
    out_provider: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let url = json::http_provider_url(input(init, init_len)?)?;
            require(out_provider)?;
            let provider = Arc::new(HttpRpcProvider::new(url));
            output(
                out_provider,
                handles::insert(Object::HttpProvider(provider)),
            )
        })
    }
}

/// # Safety
///
/// `call` is null or valid for reads of `call_len` bytes; `out_operation`
/// is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_http_provider_request(
    provider: u64,
    call: *const u8,
    call_len: usize,
    out_operation: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let provider = handles::get(provider, handles::http_provider)?;
            let call = json::rpc_call(input(call, call_len)?)?;
            require(out_operation)?;
            let operation = Operation::start(async move {
                let result = provider.request(&call.method, call.params).await?;
                Ok(Done::RpcResult(result))
            });
            start(operation, out_operation);
            Ok(())
        })
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_http_provider_free(provider: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(provider, handles::owned_http_provider)?;
            Ok(())
        })
    }
}
