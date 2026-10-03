//! The tables that `cargo xtask generate` renders each lane from. They
//! depend on nothing, so the generator builds without the library.

pub mod c_abi;
pub mod wire;

/// The §12 error codes, as the specification spells them, in status order:
/// the C ABI's status of a failure with `ERROR_CODES[i]` is `i + 1`.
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
