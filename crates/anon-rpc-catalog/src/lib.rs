#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]

pub mod c_abi;
pub mod losses;
pub mod wire;

pub const ERROR_CODES: [&str; 11] = [
    "cancelled",
    "closed",
    "reset",
    "timeout",
    "network-error",
    "protocol-error",
    "unsupported",
    "too-large",
    "queue-full",
    "permission-denied",
    "internal-error",
];

pub const RESERVED_DETAIL_KEYS: [&str; 4] = ["name", "message", "code", "stack"];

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
