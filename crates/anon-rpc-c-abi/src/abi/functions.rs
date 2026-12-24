// Generated from anon_rpc_catalog::c_abi::c_abi_exports by `cargo xtask generate`.

use super::{ANON_RPC_ABI_VERSION, AnonRpcBuffer, AnonRpcStatus};

/// Every other export's address, under its name without `anon_rpc_`,
/// for a caller that binds them once rather than looking each up.
/// `size` is the table's size in bytes and `version` is
/// `ANON_RPC_ABI_VERSION`: a caller checks both before it reads an
/// entry, so that a library of another ABI fails clearly. Entries are
/// only appended, so a newer library's table is larger.
#[repr(C)]
#[rustfmt::skip]
pub struct AnonRpcFunctions {
    pub size: u32,
    pub version: u32,
    pub abi_version: unsafe extern "C" fn() -> u32,
    pub worker_tor: unsafe extern "C" fn(*const u8, usize, *mut u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub worker_direct: unsafe extern "C" fn(*mut u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub worker_replacing: unsafe extern "C" fn(*const u8, usize, *mut u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub worker_ready: unsafe extern "C" fn(u64, *mut u64) -> AnonRpcStatus,
    pub worker_accept_log: unsafe extern "C" fn(u64, *mut u64) -> AnonRpcStatus,
    pub worker_fetch: unsafe extern "C" fn(u64, *const u8, usize, u32, *const u8, usize, *mut u64, *mut u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub worker_fetch_buffered: unsafe extern "C" fn(u64, *const u8, usize, *mut u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub worker_close: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub worker_free: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub operation_wait: unsafe extern "C" fn(u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub operation_cancel: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub operation_free: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub body_read: unsafe extern "C" fn(u64, *mut u8, usize, *mut usize, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub body_try_read: unsafe extern "C" fn(u64, *mut u8, usize, *mut usize, *mut u32, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub body_cancel: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub body_free: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub request_body_write: unsafe extern "C" fn(u64, *const u8, usize, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub request_body_finish: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub request_body_free: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub queue_new: unsafe extern "C" fn(*mut u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub queue_wait: unsafe extern "C" fn(u64, *mut u64, usize, u32, *mut usize, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub operation_notify: unsafe extern "C" fn(u64, u64, u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub body_notify: unsafe extern "C" fn(u64, u64, u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub queue_close: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub queue_free: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub pool_new: unsafe extern "C" fn(*const u8, usize, *mut u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub pool_group: unsafe extern "C" fn(u64, *const u8, usize, *mut u64, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub pool_close: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub pool_free: unsafe extern "C" fn(u64) -> AnonRpcStatus,
    pub init_check: unsafe extern "C" fn(u32, *const u8, usize, *mut AnonRpcBuffer) -> AnonRpcStatus,
    pub buffer_free: unsafe extern "C" fn(AnonRpcBuffer),
}

#[rustfmt::skip]
#[expect(clippy::cast_possible_truncation, reason = "the table is a few hundred bytes")]
static FUNCTIONS: AnonRpcFunctions = AnonRpcFunctions {
    size: size_of::<AnonRpcFunctions>() as u32,
    version: ANON_RPC_ABI_VERSION,
    abi_version: super::anon_rpc_abi_version,
    worker_tor: super::anon_rpc_worker_tor,
    worker_direct: super::anon_rpc_worker_direct,
    worker_replacing: super::anon_rpc_worker_replacing,
    worker_ready: super::anon_rpc_worker_ready,
    worker_accept_log: super::anon_rpc_worker_accept_log,
    worker_fetch: super::anon_rpc_worker_fetch,
    worker_fetch_buffered: super::anon_rpc_worker_fetch_buffered,
    worker_close: super::anon_rpc_worker_close,
    worker_free: super::anon_rpc_worker_free,
    operation_wait: super::anon_rpc_operation_wait,
    operation_cancel: super::anon_rpc_operation_cancel,
    operation_free: super::anon_rpc_operation_free,
    body_read: super::anon_rpc_body_read,
    body_try_read: super::anon_rpc_body_try_read,
    body_cancel: super::anon_rpc_body_cancel,
    body_free: super::anon_rpc_body_free,
    request_body_write: super::anon_rpc_request_body_write,
    request_body_finish: super::anon_rpc_request_body_finish,
    request_body_free: super::anon_rpc_request_body_free,
    queue_new: super::anon_rpc_queue_new,
    queue_wait: super::anon_rpc_queue_wait,
    operation_notify: super::anon_rpc_operation_notify,
    body_notify: super::anon_rpc_body_notify,
    queue_close: super::anon_rpc_queue_close,
    queue_free: super::anon_rpc_queue_free,
    pool_new: super::anon_rpc_pool_new,
    pool_group: super::anon_rpc_pool_group,
    pool_close: super::anon_rpc_pool_close,
    pool_free: super::anon_rpc_pool_free,
    init_check: super::anon_rpc_init_check,
    buffer_free: super::anon_rpc_buffer_free,
};

/// The table of every other export, which lives as long as the library.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_functions() -> *const AnonRpcFunctions {
    &raw const FUNCTIONS
}
