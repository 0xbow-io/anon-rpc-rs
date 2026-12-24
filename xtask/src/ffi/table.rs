use anon_rpc_catalog::c_abi::{CAbiExport, CallShape};

use super::source::Function;

const STATUS: &str = "AnonRpcStatus";
const BUFFER_OUT: &str = "struct AnonRpcBuffer *";
const BYTES_IN: &str = "const uint8_t *";
const HANDLE_OUT: &str = "uint64_t *";

pub fn signature(shape: CallShape) -> (&'static str, &'static [&'static str]) {
    match shape {
        CallShape::Version => ("uint32_t", &[]),
        CallShape::Create => (STATUS, &[HANDLE_OUT, BUFFER_OUT]),
        CallShape::JsonCreate => (STATUS, &[BYTES_IN, "size_t", HANDLE_OUT, BUFFER_OUT]),
        CallShape::HandleCreate | CallShape::JsonOperation => (
            STATUS,
            &["uint64_t", BYTES_IN, "size_t", HANDLE_OUT, BUFFER_OUT],
        ),
        CallShape::WorkerOperation => (STATUS, &["uint64_t", HANDLE_OUT]),
        CallShape::FetchStart => (
            STATUS,
            &[
                "uint64_t", BYTES_IN, "size_t", "uint32_t", BYTES_IN, "size_t", HANDLE_OUT,
                HANDLE_OUT, BUFFER_OUT,
            ],
        ),
        CallShape::Wait => (STATUS, &["uint64_t", BUFFER_OUT]),
        CallShape::BodyRead => (
            STATUS,
            &["uint64_t", "uint8_t *", "size_t", "size_t *", BUFFER_OUT],
        ),
        CallShape::BodyTryRead => (
            STATUS,
            &[
                "uint64_t",
                "uint8_t *",
                "size_t",
                "size_t *",
                "uint32_t *",
                BUFFER_OUT,
            ],
        ),
        CallShape::BodyWrite => (STATUS, &["uint64_t", BYTES_IN, "size_t", BUFFER_OUT]),
        CallShape::Handle => (STATUS, &["uint64_t"]),
        CallShape::Buffer => ("void", &["struct AnonRpcBuffer"]),
        CallShape::Check => (STATUS, &["uint32_t", BYTES_IN, "size_t", BUFFER_OUT]),
        CallShape::QueueWait => (
            STATUS,
            &[
                "uint64_t", HANDLE_OUT, "size_t", "uint32_t", "size_t *", BUFFER_OUT,
            ],
        ),
        CallShape::Notify => (STATUS, &["uint64_t", "uint64_t", "uint64_t", BUFFER_OUT]),
        CallShape::Functions => ("const struct AnonRpcFunctions *", &[]),
    }
}

pub fn check(functions: &[Function], table: &[CAbiExport]) -> Result<(), String> {
    for (index, function) in functions.iter().enumerate() {
        let name = &function.name;
        if functions
            .iter()
            .skip(index + 1)
            .any(|other| other.name == *name)
        {
            return Err(format!("crates/anon-rpc-c-abi exports {name} twice"));
        }
        let export = table
            .iter()
            .find(|export| export.symbol == name)
            .ok_or_else(|| format!("{name} is missing from anon_rpc_catalog's c_abi_exports"))?;
        let (returns, params) = signature(export.shape);
        let found_returns = function
            .returns
            .as_ref()
            .map_or_else(|| "void".to_owned(), super::CType::text);
        let found: Vec<String> = function.params.iter().map(|(_, ty)| ty.text()).collect();
        if found_returns != returns || found != params {
            return Err(format!(
                "{name}: the export table's {:?} shape is ({}) -> {returns}, and the Rust \
                 signature is ({}) -> {found_returns}",
                export.shape,
                params.join(", "),
                found.join(", "),
            ));
        }
    }
    for export in table {
        if !functions
            .iter()
            .any(|function| function.name == export.symbol)
        {
            return Err(format!(
                "{} is in anon_rpc_catalog's c_abi_exports, and crates/anon-rpc-c-abi doesn't export it",
                export.symbol
            ));
        }
    }
    Ok(())
}
