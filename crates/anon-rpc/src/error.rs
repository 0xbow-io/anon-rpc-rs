use std::{fmt, sync::Arc};

use crate::{Value, network::is_kind_field};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ErrorCode {
    Cancelled,
    Closed,
    Reset,
    Timeout,
    NetworkError,
    ProtocolError,
    Unsupported,
    TooLarge,
    QueueFull,
    PermissionDenied,
    InternalError,
}

impl ErrorCode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Cancelled => "cancelled",
            Self::Closed => "closed",
            Self::Reset => "reset",
            Self::Timeout => "timeout",
            Self::NetworkError => "network-error",
            Self::ProtocolError => "protocol-error",
            Self::Unsupported => "unsupported",
            Self::TooLarge => "too-large",
            Self::QueueFull => "queue-full",
            Self::PermissionDenied => "permission-denied",
            Self::InternalError => "internal-error",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Error {
    code: ErrorCode,
    message: Arc<str>,
    worker_code: Option<Arc<str>>,
    details: Arc<[(String, Value)]>,
    unsent: bool,
}

impl Error {
    pub fn new(code: ErrorCode, message: impl Into<Arc<str>>) -> Self {
        Self {
            code,
            message: message.into(),
            worker_code: None,
            details: Arc::new([]),
            unsent: false,
        }
    }

    pub(crate) fn with_details(mut self, details: Vec<(String, Value)>) -> Self {
        self.details = details.into();
        self
    }

    pub fn provider(message: impl Into<String>) -> Self {
        Self::new(ErrorCode::NetworkError, message.into())
    }

    pub(crate) fn unsent() -> Self {
        let unsent = Self::new(ErrorCode::NetworkError, "HTTP: connection reset");
        Self {
            unsent: true,
            ..unsent
        }
    }

    pub(crate) fn is_unsent(&self) -> bool {
        self.unsent
    }

    pub(crate) fn closed() -> Self {
        Self::new(ErrorCode::Closed, "worker closed")
    }

    pub fn code(&self) -> ErrorCode {
        self.code
    }

    pub fn worker_code(&self) -> Option<&str> {
        self.worker_code.as_deref()
    }

    pub fn details(&self) -> &[(String, Value)] {
        &self.details
    }

    pub(crate) fn without_network_kind(&self) -> Self {
        let mut error = self.clone();
        if self.details.iter().any(|(name, _)| is_kind_field(name)) {
            error.details = self
                .details
                .iter()
                .filter(|(name, _)| !is_kind_field(name))
                .cloned()
                .collect();
        }
        error
    }

    pub fn is_tor_exit_failure(&self) -> bool {
        self.details.iter().any(|(name, value)| {
            name == "torKind"
                && matches!(value, Value::String(kind) if TOR_EXIT_FAILURE_KINDS.contains(&kind.as_str()))
        })
    }
}

pub const TOR_EXIT_FAILURE_KINDS: [&str; 13] = [
    "RemoteNetworkTimeout",
    "RemoteNetworkFailed",
    "RemoteStreamError",
    "RemoteStreamClosed",
    "RemoteStreamReset",
    "ExitTimeout",
    "ExitPolicyRejected",
    "RemoteHostNotFound",
    "RemoteHostResolutionFailed",
    "CircuitCollapse",
    "CircuitRefused",
    "TorNetworkTimeout",
    "RelayTooBusy",
];

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for Error {}
