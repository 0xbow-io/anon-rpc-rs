use std::sync::{Mutex, MutexGuard, PoisonError};

use anon_rpc::ErrorCode;
use anon_rpc_wire::{Failure as FailureJson, WireError};

use crate::abi::{ANON_RPC_STATUS_INTERNAL_ERROR, AnonRpcStatus};

/// The §12 error codes in status order: the status of a failure with
/// `ERROR_CODES[i]` is `i + 1`.
const ERROR_CODES: [ErrorCode; 11] = [
    ErrorCode::Cancelled,
    ErrorCode::Closed,
    ErrorCode::Reset,
    ErrorCode::Timeout,
    ErrorCode::NetworkError,
    ErrorCode::ProtocolError,
    ErrorCode::Unsupported,
    ErrorCode::TooLarge,
    ErrorCode::QueueFull,
    ErrorCode::PermissionDenied,
    ErrorCode::InternalError,
];

/// Every [`ErrorCode`], in the order of their statuses, which start at 1.
pub fn error_codes() -> &'static [ErrorCode] {
    &ERROR_CODES
}

pub(crate) fn status(code: ErrorCode) -> AnonRpcStatus {
    ERROR_CODES
        .iter()
        .position(|c| *c == code)
        .map_or(ANON_RPC_STATUS_INTERNAL_ERROR, |i| i as AnonRpcStatus + 1)
}

/// A failure that crosses the ABI as `{code, message}`, with the
/// `worker_code` a worker failed with when there is one. A message the
/// library writes never contains request or response content; a worker's
/// message is the worker's own.
#[derive(Clone, Debug)]
pub(crate) struct AbiError {
    pub(crate) code: ErrorCode,
    message: String,
    worker_code: Option<String>,
}

impl AbiError {
    pub(crate) fn new(code: ErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            worker_code: None,
        }
    }

    pub(crate) fn unsupported(message: impl Into<String>) -> Self {
        Self::new(ErrorCode::Unsupported, message)
    }

    pub(crate) fn cancelled() -> Self {
        Self::new(ErrorCode::Cancelled, "operation cancelled")
    }

    pub(crate) fn json(&self) -> Vec<u8> {
        anon_rpc_wire::render(&FailureJson::new(
            self.code,
            self.message.clone(),
            self.worker_code.as_deref(),
        ))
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
