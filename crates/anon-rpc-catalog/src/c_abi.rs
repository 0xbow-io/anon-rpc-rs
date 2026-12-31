#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CAbiExport {
    pub symbol: &'static str,
    pub shape: CallShape,
    pub ownership: Ownership,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallShape {
    Version,
    Create,
    JsonCreate,
    HandleCreate,
    WorkerOperation,
    JsonOperation,
    FetchStart,
    Wait,
    BodyRead,
    BodyTryRead,
    BodyWrite,
    Handle,
    Buffer,
    Check,
    QueueWait,
    Notify,
    Functions,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ownership {
    Borrows,
    CreatesHandles,
    ReturnsBuffer,
    FreesHandle,
    FreesBuffer,
}

const fn export(symbol: &'static str, shape: CallShape, ownership: Ownership) -> CAbiExport {
    CAbiExport {
        symbol,
        shape,
        ownership,
    }
}

const EXPORTS: &[CAbiExport] = {
    use CallShape::{
        BodyRead, BodyTryRead, BodyWrite, Buffer, Check, Create, FetchStart, Functions, Handle,
        HandleCreate, JsonCreate, JsonOperation, Notify, QueueWait, Version, Wait, WorkerOperation,
    };
    use Ownership::{Borrows, CreatesHandles, FreesBuffer, FreesHandle, ReturnsBuffer};
    &[
        export("anon_rpc_abi_version", Version, Borrows),
        export("anon_rpc_worker_tor", JsonCreate, CreatesHandles),
        export("anon_rpc_worker_direct", Create, CreatesHandles),
        export("anon_rpc_worker_replacing", JsonCreate, CreatesHandles),
        export("anon_rpc_worker_ready", WorkerOperation, CreatesHandles),
        export(
            "anon_rpc_worker_accept_log",
            WorkerOperation,
            CreatesHandles,
        ),
        export("anon_rpc_worker_fetch", FetchStart, CreatesHandles),
        export(
            "anon_rpc_worker_fetch_buffered",
            JsonOperation,
            CreatesHandles,
        ),
        export("anon_rpc_worker_close", Handle, Borrows),
        export("anon_rpc_worker_free", Handle, FreesHandle),
        export("anon_rpc_operation_wait", Wait, ReturnsBuffer),
        export("anon_rpc_operation_cancel", Handle, Borrows),
        export("anon_rpc_operation_free", Handle, FreesHandle),
        export("anon_rpc_body_read", BodyRead, Borrows),
        export("anon_rpc_body_try_read", BodyTryRead, Borrows),
        export("anon_rpc_body_cancel", Handle, Borrows),
        export("anon_rpc_body_free", Handle, FreesHandle),
        export("anon_rpc_request_body_write", BodyWrite, Borrows),
        export("anon_rpc_request_body_finish", Handle, Borrows),
        export("anon_rpc_request_body_free", Handle, FreesHandle),
        export("anon_rpc_queue_new", Create, CreatesHandles),
        export("anon_rpc_queue_wait", QueueWait, Borrows),
        export("anon_rpc_operation_notify", Notify, Borrows),
        export("anon_rpc_body_notify", Notify, Borrows),
        export("anon_rpc_queue_close", Handle, Borrows),
        export("anon_rpc_queue_free", Handle, FreesHandle),
        export("anon_rpc_pool_new", JsonCreate, CreatesHandles),
        export("anon_rpc_pool_group", HandleCreate, CreatesHandles),
        export("anon_rpc_pool_close", Handle, Borrows),
        export("anon_rpc_pool_free", Handle, FreesHandle),
        export("anon_rpc_init_check", Check, Borrows),
        export("anon_rpc_buffer_free", Buffer, FreesBuffer),
        export("anon_rpc_functions", Functions, Borrows),
        export("anon_rpc_worker_nym", JsonCreate, CreatesHandles),
        export("anon_rpc_worker_nox", JsonCreate, CreatesHandles),
    ]
};

pub fn c_abi_exports() -> &'static [CAbiExport] {
    EXPORTS
}
