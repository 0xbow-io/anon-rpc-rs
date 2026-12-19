use anon_rpc_tor::kind::{Kind, of_end_reason};
use tor_cell::relaycell::msg::EndReason;
use tor_error::{ErrorKind as EK, HasKind as _};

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

#[test]
fn kinds_carry_artis_names() {
    for &kind in Kind::ALL {
        assert_eq!(kind.name(), format!("{:?}", arti(kind)));
    }
}

#[test]
fn end_reasons_map_as_arti_maps_them() {
    for reason in 0..=u8::MAX {
        let theirs = EndReason::from(reason).kind();
        assert_eq!(arti(of_end_reason(reason)), theirs, "reason {reason}");
    }
}
