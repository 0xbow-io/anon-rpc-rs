use anon_rpc::ErrorCode;
use anon_rpc_catalog::ERROR_CODES;
use anon_rpc_wire::{Failure as FailureJson, WireError};

use crate::abi::{ANON_RPC_STATUS_INTERNAL_ERROR, AnonRpcStatus};

pub(crate) fn status(code: ErrorCode) -> AnonRpcStatus {
    ERROR_CODES
        .iter()
        .position(|c| *c == code.as_str())
        .and_then(|i| AnonRpcStatus::try_from(i + 1).ok())
        .unwrap_or(ANON_RPC_STATUS_INTERNAL_ERROR)
}

#[derive(Clone, Debug)]
pub(crate) struct AbiError {
    pub(crate) code: ErrorCode,
    message: String,
    worker_code: Option<String>,
    details: Option<anon_rpc_wire::Value>,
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

pub(crate) enum Failure {
    InvalidHandle,
    Error(AbiError),
}

impl From<AbiError> for Failure {
    fn from(error: AbiError) -> Self {
        Self::Error(error)
    }
}

pub(crate) use anon_rpc_wire::host::lock;
