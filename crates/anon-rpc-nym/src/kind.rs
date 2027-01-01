use crate::gateway::GatewayError;
use crate::link::LinkError;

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
    ClientLimit,
    ClockSkew,
    CredentialsRequired,
    DirectoryStale,
    DirectoryUnavailable,
    DirectoryUntrusted,
    ExitRefused,
    ExitUnavailable,
    GatewayIdentity,
    GatewayUnavailable,
    Internal,
    InvalidStreamTarget,
    LocalNetworkError,
    PersistentStateAccessFailed,
    RemoteConnectionRefused,
    RemoteHostNotFound,
    RemoteStreamReset,
    ReplyBlocksExhausted,
    StreamTimeout,
);

impl From<LinkError> for Kind {
    fn from(error: LinkError) -> Self {
        match error {
            LinkError::Gateway(GatewayError::Identity) => Self::GatewayIdentity,
            LinkError::Gateway(
                GatewayError::CredentialsRequired | GatewayError::OutOfBandwidth,
            ) => Self::CredentialsRequired,
            LinkError::Upgrade
            | LinkError::WebSocket
            | LinkError::Closed
            | LinkError::Overflow
            | LinkError::Gateway(_) => Self::GatewayUnavailable,
        }
    }
}
