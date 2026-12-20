use super::{
    ANON_RPC_INIT_BUNDLE, ANON_RPC_INIT_POOL, ANON_RPC_INIT_REPLACING, ANON_RPC_INIT_SPECIFIER,
    ANON_RPC_INIT_TOR, AbiError, AnonRpcBuffer, AnonRpcStatus, export, input, json, pool_init,
    provider, replacing_init,
};

/// # Safety
///
/// `init` is null or valid for reads of `init_len` bytes; `out_error` is
/// null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_init_check(
    kind: u32,
    init: *const u8,
    init_len: usize,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let init = input(init, init_len)?;
            match kind {
                ANON_RPC_INIT_TOR => {
                    json::tor_config(init)?;
                }
                ANON_RPC_INIT_SPECIFIER => {
                    json::worker_init(init, provider::provider().1)?;
                }
                ANON_RPC_INIT_BUNDLE => {
                    json::bundle_init(init)?;
                }
                ANON_RPC_INIT_REPLACING => {
                    replacing_init(init, &[])?;
                }
                ANON_RPC_INIT_POOL => {
                    pool_init(init, &[])?;
                }
                _ => return Err(AbiError::unsupported("unknown init kind").into()),
            }
            Ok(())
        })
    }
}
