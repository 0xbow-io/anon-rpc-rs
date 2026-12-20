use std::fmt::Write as _;

use anon_rpc_tor::kind::Kind;
use tor_cell::relaycell::msg::EndReason;
use tor_error::{ErrorKind as EK, HasKind as _};

pub const VECTORS: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../anon-rpc-tor/tests/vectors/kinds.txt"
);

const HEADER: &str = "\
# anon-rpc-tor's error kinds against Arti 0.49's tor-error ErrorKind, written by
# `cargo run --bin kind-vectors` in crates/anon-rpc-tor-sim/arti.
# `kind <name>`: Arti's name for each kind, in the order of `Kind::ALL`.
# `end-reason <reason> <name>`: the kind Arti gives each END reason byte.
";

fn arti(kind: Kind) -> EK {
    match kind {
        Kind::BadApiUsage => EK::BadApiUsage,
        Kind::BootstrapRequired => EK::BootstrapRequired,
        Kind::CacheAccessFailed => EK::CacheAccessFailed,
        Kind::CacheCorrupted => EK::CacheCorrupted,
        Kind::CircuitCollapse => EK::CircuitCollapse,
        Kind::CircuitRefused => EK::CircuitRefused,
        Kind::ClockSkew => EK::ClockSkew,
        Kind::ExitPolicyRejected => EK::ExitPolicyRejected,
        Kind::ExitTimeout => EK::ExitTimeout,
        Kind::ForbiddenStreamTarget => EK::ForbiddenStreamTarget,
        Kind::FsPermissions => EK::FsPermissions,
        Kind::Internal => EK::Internal,
        Kind::InvalidStreamTarget => EK::InvalidStreamTarget,
        Kind::LocalNetworkError => EK::LocalNetworkError,
        Kind::NoPath => EK::NoPath,
        Kind::OnionServiceConnectionFailed => EK::OnionServiceConnectionFailed,
        Kind::OnionServiceMissingClientAuth => EK::OnionServiceMissingClientAuth,
        Kind::OnionServiceNotFound => EK::OnionServiceNotFound,
        Kind::OnionServiceProtocolViolation => EK::OnionServiceProtocolViolation,
        Kind::PersistentStateAccessFailed => EK::PersistentStateAccessFailed,
        Kind::PersistentStateCorrupted => EK::PersistentStateCorrupted,
        Kind::RelayIdMismatch => EK::RelayIdMismatch,
        Kind::RelayTooBusy => EK::RelayTooBusy,
        Kind::RemoteConnectionRefused => EK::RemoteConnectionRefused,
        Kind::RemoteHostNotFound => EK::RemoteHostNotFound,
        Kind::RemoteHostResolutionFailed => EK::RemoteHostResolutionFailed,
        Kind::RemoteNetworkFailed => EK::RemoteNetworkFailed,
        Kind::RemoteNetworkTimeout => EK::RemoteNetworkTimeout,
        Kind::RemoteStreamClosed => EK::RemoteStreamClosed,
        Kind::RemoteStreamError => EK::RemoteStreamError,
        Kind::RemoteStreamReset => EK::RemoteStreamReset,
        Kind::SoftwareDeprecated => EK::SoftwareDeprecated,
        Kind::TorAccessFailed => EK::TorAccessFailed,
        Kind::TorDirectoryError => EK::TorDirectoryError,
        Kind::TorNetworkTimeout => EK::TorNetworkTimeout,
        Kind::TorProtocolViolation => EK::TorProtocolViolation,
        Kind::TransientFailure => EK::TransientFailure,
    }
}

pub fn render() -> String {
    let mut out = String::from(HEADER);
    for &kind in Kind::ALL {
        let _ = writeln!(out, "kind {:?}", arti(kind));
    }
    for reason in 0..=u8::MAX {
        let kind = EndReason::from(reason).kind();
        let _ = writeln!(out, "end-reason {reason} {kind:?}");
    }
    out
}
