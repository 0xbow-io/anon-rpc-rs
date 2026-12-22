use crate::cert::CertError;
use crate::channel::ChannelError;
use crate::circuit::CircuitError;
use crate::relay::{
    END_REASON_CONNECTREFUSED, END_REASON_CONNRESET, END_REASON_DESTROY, END_REASON_DONE,
    END_REASON_EXITPOLICY, END_REASON_HIBERNATING, END_REASON_INTERNAL, END_REASON_NOROUTE,
    END_REASON_NOTDIRECTORY, END_REASON_RESOLVEFAILED, END_REASON_RESOURCELIMIT,
    END_REASON_TIMEOUT, END_REASON_TORPROTOCOL, RelayError,
};
use crate::stream::StreamError;

macro_rules! kinds {
    ($($name:ident),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        pub enum Kind {
            $($name),+
        }

        impl Kind {
            pub const ALL: &'static [Kind] = &[$(Kind::$name),+];

            pub fn name(self) -> &'static str {
                match self {
                    $(Kind::$name => stringify!($name)),+
                }
            }
        }
    };
}

kinds!(
    BadApiUsage,
    BootstrapRequired,
    CacheAccessFailed,
    CacheCorrupted,
    CircuitCollapse,
    CircuitRefused,
    ClockSkew,
    ExitPolicyRejected,
    ExitTimeout,
    ForbiddenStreamTarget,
    FsPermissions,
    Internal,
    InvalidStreamTarget,
    LocalNetworkError,
    NoPath,
    OnionServiceConnectionFailed,
    OnionServiceMissingClientAuth,
    OnionServiceNotFound,
    OnionServiceProtocolViolation,
    PersistentStateAccessFailed,
    PersistentStateCorrupted,
    RelayIdMismatch,
    RelayTooBusy,
    RemoteConnectionRefused,
    RemoteHostNotFound,
    RemoteHostResolutionFailed,
    RemoteNetworkFailed,
    RemoteNetworkTimeout,
    RemoteStreamClosed,
    RemoteStreamError,
    RemoteStreamReset,
    SoftwareDeprecated,
    TorAccessFailed,
    TorDirectoryError,
    TorNetworkTimeout,
    TorProtocolViolation,
    TransientFailure,
);

pub fn of_end_reason(reason: u8) -> Kind {
    match reason {
        END_REASON_RESOLVEFAILED => Kind::RemoteHostResolutionFailed,
        END_REASON_CONNECTREFUSED => Kind::RemoteConnectionRefused,
        END_REASON_EXITPOLICY if !sim_canary!("client-exit-refusal-unnamed") => {
            Kind::ExitPolicyRejected
        }
        END_REASON_DESTROY => Kind::CircuitCollapse,
        END_REASON_DONE => Kind::RemoteStreamClosed,
        END_REASON_TIMEOUT => Kind::ExitTimeout,
        END_REASON_NOROUTE => Kind::RemoteNetworkFailed,
        END_REASON_HIBERNATING | END_REASON_RESOURCELIMIT => Kind::RelayTooBusy,
        END_REASON_INTERNAL | END_REASON_TORPROTOCOL | END_REASON_NOTDIRECTORY => {
            Kind::TorProtocolViolation
        }
        END_REASON_CONNRESET => Kind::RemoteStreamReset,
        _ => Kind::RemoteStreamError,
    }
}

pub(crate) fn of_destroy(hops_built: u8) -> Kind {
    if hops_built == 0 {
        Kind::CircuitRefused
    } else {
        Kind::CircuitCollapse
    }
}

impl ChannelError {
    pub fn kind(&self) -> Kind {
        match self {
            Self::CertsExpired { .. } => Kind::ClockSkew,
            Self::Cert(CertError::SignerMismatch | CertError::MissingSigner) => {
                Kind::TorProtocolViolation
            }
            Self::Cell(_)
            | Self::Link(_)
            | Self::Cert(_)
            | Self::CrossCert(_)
            | Self::UnexpectedCell(_)
            | Self::TooManyCells
            | Self::BadRsaIdentity
            | Self::IdentityMismatch
            | Self::TlsCertMismatch => Kind::TorAccessFailed,
        }
    }
}

impl CircuitError {
    pub fn kind(&self) -> Kind {
        match self {
            Self::Handshake(_)
            | Self::Relay(_)
            | Self::Crypt(_)
            | Self::UnexpectedCell(_)
            | Self::UnexpectedRelay(_)
            | Self::Unrecognized
            | Self::BadExtensions => Kind::TorProtocolViolation,
            Self::NotOpen | Self::Destroyed(_) | Self::Truncated(_) => Kind::CircuitCollapse,
            Self::Busy | Self::BadRequestExtensions => Kind::BadApiUsage,
            Self::RelayEarlyExhausted => Kind::Internal,
        }
    }
}

impl StreamError {
    pub fn kind(&self) -> Kind {
        match self {
            Self::TooManyStreams | Self::IdsExhausted | Self::WrongHop(_) => Kind::BadApiUsage,
            Self::UnknownStream(_)
            | Self::Unexpected { .. }
            | Self::InboundFull(_)
            | Self::Relay(_) => Kind::TorProtocolViolation,
        }
    }
}

impl RelayError {
    pub fn kind(self) -> Kind {
        Kind::TorProtocolViolation
    }
}
