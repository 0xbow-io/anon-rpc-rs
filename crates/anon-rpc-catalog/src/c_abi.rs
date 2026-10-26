/// One exported function of the C ABI. [`c_abi_exports`] lists them all; a
/// test holds the table, the header and the built library's exported
/// symbols equal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CAbiExport {
    /// The exported symbol, which starts with `anon_rpc_`.
    pub symbol: &'static str,
    /// How the function is called.
    pub shape: CallShape,
    /// What the caller owns afterwards.
    pub ownership: Ownership,
}

/// The calling pattern of an export.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallShape {
    /// No arguments; returns a version number.
    Version,
    /// JSON in; a new handle out.
    JsonCreate,
    /// JSON in; new worker and provider handles out.
    SpecifierCreate,
    /// Bundle bytes and JSON in; a new handle out.
    BundleCreate,
    /// Bundle bytes and JSON in; a new handle and, for a specifier start, a
    /// provider handle out.
    StartCreate,
    /// A handle and JSON in; a new handle out.
    HandleCreate,
    /// A worker handle in; a new operation handle out.
    WorkerOperation,
    /// A provider handle in; a new operation handle out.
    ProviderOperation,
    /// A provider handle, a request id and JSON in; nothing out.
    ProviderRespond,
    /// A handle and JSON in; a new operation handle out.
    JsonOperation,
    /// A worker handle, a JSON request head and a body in; an operation
    /// handle and, for a streamed body, a request body handle out.
    FetchStart,
    /// An operation handle in; blocks, then returns its JSON result.
    Wait,
    /// A body handle and a caller buffer in; blocks, then returns a count.
    BodyRead,
    /// A request body handle and bytes in; blocks until they are taken.
    BodyWrite,
    /// A handle in; nothing out.
    Handle,
    /// A buffer the library returned, in.
    Buffer,
    /// A constructor's kind and JSON in; nothing out.
    Check,
}

/// The ownership rule of an export. Any export with an error buffer also
/// hands the caller that buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ownership {
    /// Borrows its arguments and returns nothing the caller frees.
    Borrows,
    /// Returns new handles, which the caller frees with their kind's
    /// `_free`.
    CreatesHandles,
    /// Returns a JSON buffer, which the caller frees; a response head in it
    /// also hands the caller its body handle.
    ReturnsBuffer,
    /// Frees the handle it is given.
    FreesHandle,
    /// Frees the buffer it is given.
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
    use CallShape::*;
    use Ownership::*;
    &[
        export("anon_rpc_abi_version", Version, Borrows),
        export("anon_rpc_worker_tor", JsonCreate, CreatesHandles),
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

/// Every export of the C ABI, the single authority for its symbols.
pub fn c_abi_exports() -> &'static [CAbiExport] {
    EXPORTS
}
