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
    SpecifierCreate,
    BundleCreate,
    StartCreate,
    HandleCreate,
    WorkerOperation,
    ProviderOperation,
    ProviderRespond,
    JsonOperation,
    FetchStart,
    Wait,
    BodyRead,
    BodyWrite,
    Handle,
    Buffer,
    Check,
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
        BodyRead, BodyWrite, Buffer, BundleCreate, Check, Create, FetchStart, Handle, HandleCreate,
        JsonCreate, JsonOperation, ProviderOperation, ProviderRespond, SpecifierCreate,
        StartCreate, Version, Wait, WorkerOperation,
    };
    use Ownership::{Borrows, CreatesHandles, FreesBuffer, FreesHandle, ReturnsBuffer};
    &[
        export("anon_rpc_abi_version", Version, Borrows),
        export("anon_rpc_worker_tor", JsonCreate, CreatesHandles),
        export("anon_rpc_worker_direct", Create, CreatesHandles),
        export("anon_rpc_worker_new", SpecifierCreate, CreatesHandles),
        export("anon_rpc_worker_from_bundle", BundleCreate, CreatesHandles),
        export("anon_rpc_worker_replacing", StartCreate, CreatesHandles),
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
        export("anon_rpc_body_cancel", Handle, Borrows),
        export("anon_rpc_body_free", Handle, FreesHandle),
        export("anon_rpc_request_body_write", BodyWrite, Borrows),
        export("anon_rpc_request_body_finish", Handle, Borrows),
        export("anon_rpc_request_body_free", Handle, FreesHandle),
        export("anon_rpc_provider_next", ProviderOperation, CreatesHandles),
        export("anon_rpc_provider_respond", ProviderRespond, Borrows),
        export("anon_rpc_provider_free", Handle, FreesHandle),
        export("anon_rpc_http_provider_new", JsonCreate, CreatesHandles),
        export(
            "anon_rpc_http_provider_request",
            JsonOperation,
            CreatesHandles,
        ),
        export("anon_rpc_http_provider_free", Handle, FreesHandle),
        export("anon_rpc_pool_new", StartCreate, CreatesHandles),
        export("anon_rpc_pool_group", HandleCreate, CreatesHandles),
        export("anon_rpc_pool_close", Handle, Borrows),
        export("anon_rpc_pool_free", Handle, FreesHandle),
        export("anon_rpc_init_check", Check, Borrows),
        export("anon_rpc_buffer_free", Buffer, FreesBuffer),
    ]
};

pub fn c_abi_exports() -> &'static [CAbiExport] {
    EXPORTS
}
