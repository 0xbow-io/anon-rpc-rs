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

/// The properties a failed call's details (§8) never set on an error, since
/// the error has them of its own. Every lane that turns details into
/// properties skips them.
pub const RESERVED_DETAIL_KEYS: [&str; 4] = ["name", "message", "code", "stack"];

/// The kinds of Tor failure, as a Tor worker reports them in a failed call's
/// `torKind` detail (§8), that mean the circuit's exit did not open the
/// stream: Arti's `ErrorKind` names. Nothing reached the destination, and a
/// new `anonOptions.isolationKey` gets a new circuit, where the request may
/// succeed. `RelayTooBusy` is an exit that ended the stream as hibernating or
/// out of resources, which C tor retries on a new circuit. A destination that
/// refused the connection (`RemoteConnectionRefused`) is not among them. The
/// anon-rpc crate holds this list to Arti's `ErrorKind`.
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
