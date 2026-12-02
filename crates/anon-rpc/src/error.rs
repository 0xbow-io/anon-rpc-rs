use std::{fmt, sync::Arc};

use crate::Value;

/// Why an operation failed: the `KpsErrorCode` strings of the anon-rpc
/// specification, §12.
///
/// Branch on the code; the error's message is diagnostic only.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ErrorCode {
    /// `cancelled`
    Cancelled,
    /// `closed`
    Closed,
    /// `reset`
    Reset,
    /// `timeout`
    Timeout,
    /// `network-error`
    NetworkError,
    /// `protocol-error`
    ProtocolError,
    /// `unsupported`
    Unsupported,
    /// `too-large`
    TooLarge,
    /// `queue-full`
    QueueFull,
    /// `permission-denied`
    PermissionDenied,
    /// `internal-error`
    InternalError,
}

impl ErrorCode {
    /// The code as the specification spells it, such as `"network-error"`.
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

    /// The code spelled `code`, if it is one of the specification's.
    pub(crate) fn parse(code: &str) -> Option<Self> {
        [
            Self::Cancelled,
            Self::Closed,
            Self::Reset,
            Self::Timeout,
            Self::NetworkError,
            Self::ProtocolError,
            Self::Unsupported,
            Self::TooLarge,
            Self::QueueFull,
            Self::PermissionDenied,
            Self::InternalError,
        ]
        .into_iter()
        .find(|c| c.as_str() == code)
    }
}

/// An `anon-rpc` failure: a machine-readable [`ErrorCode`], a
/// human-readable message, and the details a worker gave with it.
///
/// Messages the host generates never contain request or response content. A
/// failure a worker reports carries the worker's message, which is untrusted
/// application data.
#[derive(Clone, Debug)]
pub struct Error {
    code: ErrorCode,
    message: Arc<str>,
    worker_code: Option<Arc<str>>,
    details: Arc<[(String, Value)]>,
    /// Set on the refusal of a specifier that pins another bundle, which a
    /// replacing worker remembers (§5.1).
    hash_refusal: bool,
}

impl Error {
    /// A failure with `code`, as a binding reports one of its own.
    pub fn new(code: ErrorCode, message: impl Into<Arc<str>>) -> Self {
        Self {
            code,
            message: message.into(),
            worker_code: None,
            details: Arc::new([]),
            hash_refusal: false,
        }
    }

    /// A failure a worker reported, through `signalFailed` or by failing a
    /// call, with the worker's code when it gave one.
    pub(crate) fn worker(code: Option<&str>, message: impl Into<Arc<str>>) -> Self {
        Self {
            code: code
                .and_then(ErrorCode::parse)
                .unwrap_or(ErrorCode::InternalError),
            message: message.into(),
            worker_code: code.map(Arc::from),
            details: Arc::new([]),
            hash_refusal: false,
        }
    }

    /// This failure with `details` (§8).
    pub(crate) fn with_details(mut self, details: Vec<(String, Value)>) -> Self {
        self.details = details.into();
        self
    }

    /// A failure of an [`RpcProvider`](crate::RpcProvider) request, with code
    /// [`ErrorCode::NetworkError`].
    pub fn provider(message: impl Into<String>) -> Self {
        Self::new(ErrorCode::NetworkError, message.into())
    }

    pub(crate) fn closed() -> Self {
        Self::new(ErrorCode::Closed, "worker closed")
    }

    /// This failure, marked as the refusal of a specifier that pins a
    /// bundle other than the host requires.
    pub(crate) fn hash_refusal(mut self) -> Self {
        self.hash_refusal = true;
        self
    }

    /// Whether this is the refusal of a specifier that pins a bundle other
    /// than the host requires.
    pub(crate) fn is_hash_refusal(&self) -> bool {
        self.hash_refusal
    }

    /// The reason for the failure.
    pub fn code(&self) -> ErrorCode {
        self.code
    }

    /// The code a worker gave when it failed, as it gave it, such as
    /// `"unsupported-chain"`. [`code`](Self::code) is the matching
    /// specification code, or [`ErrorCode::InternalError`] when there is none.
    pub fn worker_code(&self) -> Option<&str> {
        self.worker_code.as_deref()
    }

    /// The other properties the failure carried, by name, each a plain value
    /// (§8, §9.4), such as `torKind`: Arti's kind for a failed Tor stream, as
    /// tor-js reports it. A worker's details are its own data, which a host
    /// can branch on as on [`worker_code`](Self::worker_code).
    pub fn details(&self) -> &[(String, Value)] {
        &self.details
    }

    /// Whether the failure's `torKind` detail says the circuit's exit did not
    /// open the stream. A failed fetch's exit-failure kind comes from that
    /// attempt's stream failing to open, before any request byte was sent on
    /// it. A redirect followed before that attempt did reach its
    /// destination. A new `anonOptions.isolationKey` gets a new circuit,
    /// where the request may succeed. A destination that refused the
    /// connection is not one.
    pub fn is_tor_exit_failure(&self) -> bool {
        self.details.iter().any(|(name, value)| {
            name == "torKind"
                && matches!(value, Value::String(kind) if TOR_EXIT_FAILURE_KINDS.contains(&kind.as_str()))
        })
    }
}

/// The `torKind` values of a Tor exit failure: Arti's `ErrorKind` names, as
/// `anon_rpc_catalog::TOR_EXIT_FAILURE_KINDS` lists them for every lane.
pub(crate) const TOR_EXIT_FAILURE_KINDS: [&str; 13] = [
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

#[cfg(test)]
mod tests {
    use super::{ErrorCode, TOR_EXIT_FAILURE_KINDS};

    #[test]
    fn tor_exit_failure_kinds_are_the_catalogs() {
        assert_eq!(
            TOR_EXIT_FAILURE_KINDS,
            anon_rpc_catalog::TOR_EXIT_FAILURE_KINDS
        );
    }

    /// Each name is an Arti `ErrorKind`, by its name as `torKind` spells it.
    #[cfg(feature = "tor")]
    #[test]
    fn tor_exit_failure_kinds_are_artis() {
        use arti_client::ErrorKind as K;
        let kinds = [
            K::RemoteNetworkTimeout,
            K::RemoteNetworkFailed,
            K::RemoteStreamError,
            K::RemoteStreamClosed,
            K::RemoteStreamReset,
            K::ExitTimeout,
            K::ExitPolicyRejected,
            K::RemoteHostNotFound,
            K::RemoteHostResolutionFailed,
            K::CircuitCollapse,
            K::CircuitRefused,
            K::TorNetworkTimeout,
            K::RelayTooBusy,
        ];
        assert_eq!(
            kinds.map(|kind| format!("{kind:?}")),
            TOR_EXIT_FAILURE_KINDS
        );
    }

    #[test]
    fn codes_match_the_specification() {
        let spec = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../SPEC.md"))
            .expect("read SPEC.md");
        let union = spec
            .split_once("export type KpsErrorCode =")
            .and_then(|(_, rest)| rest.split_once(';'))
            .expect("SPEC.md defines KpsErrorCode")
            .0;
        let expected: Vec<&str> = union.split('"').skip(1).step_by(2).collect();

        let codes = [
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
        let actual: Vec<&str> = codes.iter().map(|c| c.as_str()).collect();
        assert_eq!(actual, expected);
    }
}
