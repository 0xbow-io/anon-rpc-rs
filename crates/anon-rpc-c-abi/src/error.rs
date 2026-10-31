use std::sync::{Mutex, MutexGuard, PoisonError};

use anon_rpc::ErrorCode;
use anon_rpc_catalog::ERROR_CODES;
use anon_rpc_wire::{Failure as FailureJson, WireError};

use crate::abi::{ANON_RPC_STATUS_INTERNAL_ERROR, AnonRpcStatus};

/// The status of a failure with `code`: its position in [`ERROR_CODES`]
/// plus one.
pub(crate) fn status(code: ErrorCode) -> AnonRpcStatus {
    ERROR_CODES
        .iter()
        .position(|c| *c == code.as_str())
        .map_or(ANON_RPC_STATUS_INTERNAL_ERROR, |i| i as AnonRpcStatus + 1)
}

/// A failure that crosses the ABI as `{code, message}`, with the
/// `worker_code` a worker failed with and the failure's `details` (§8) when
/// it has them. A message the
/// library writes never contains request or response content; a worker's
/// message is the worker's own.
#[derive(Clone, Debug)]
pub(crate) struct AbiError {
    pub(crate) code: ErrorCode,
    message: String,
    worker_code: Option<String>,
    details: Option<serde_json::Value>,
}

impl AbiError {
    pub(crate) fn new(code: ErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            worker_code: None,
            details: None,
        }
    }

    pub(crate) fn unsupported(message: impl Into<String>) -> Self {
        Self::new(ErrorCode::Unsupported, message)
    }

    pub(crate) fn cancelled() -> Self {
        Self::new(ErrorCode::Cancelled, "operation cancelled")
    }

    pub(crate) fn json(&self) -> Vec<u8> {
        anon_rpc_wire::render(&FailureJson {
            details: self.details.clone(),
            ..FailureJson::new(self.code, self.message.clone(), self.worker_code.as_deref())
        })
    }
}

impl From<WireError> for AbiError {
    fn from(error: WireError) -> Self {
        Self::new(error.code(), error.message())
    }
}

impl From<anon_rpc::Error> for AbiError {
    fn from(error: anon_rpc::Error) -> Self {
        Self {
            code: error.code(),
            message: error.to_string(),
            worker_code: error.worker_code().map(str::to_owned),
            details: FailureJson::from(&error).details,
        }
    }
}

/// Why an export failed.
pub(crate) enum Failure {
    /// A handle that is unknown, freed, or of another kind.
    InvalidHandle,
    Error(AbiError),
}

impl From<AbiError> for Failure {
    fn from(error: AbiError) -> Self {
        Self::Error(error)
    }
}

/// Lock `mutex`, ignoring poison: a panic is reported as `internal-error`
/// and leaves the guarded state consistent.
pub(crate) fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}
