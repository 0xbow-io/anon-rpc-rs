use std::fmt;

use anon_rpc_tor::kind::Kind;
use poll_loop::NetError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    Tor { kind: Kind, detail: String },
    Closed,
    Full(&'static str),
    Net(NetError),
    NoDirectory,
}

impl Failure {
    pub(crate) fn tor(kind: Kind, detail: impl Into<String>) -> Failure {
        Failure::Tor {
            kind,
            detail: detail.into(),
        }
    }

    pub fn kind(&self) -> Option<Kind> {
        match self {
            Failure::Tor { kind, .. } => Some(*kind),
            Failure::Closed | Failure::Full(_) | Failure::Net(_) | Failure::NoDirectory => None,
        }
    }

    pub fn tor_kind(&self) -> Option<&'static str> {
        self.kind().map(Kind::name)
    }

    pub fn is_storage(&self) -> bool {
        matches!(
            self.kind(),
            Some(
                Kind::FsPermissions
                    | Kind::PersistentStateAccessFailed
                    | Kind::PersistentStateCorrupted
                    | Kind::CacheAccessFailed
                    | Kind::CacheCorrupted
            )
        )
    }

    pub fn is_obsolete(&self) -> bool {
        self.kind() == Some(Kind::SoftwareDeprecated)
    }

    pub fn is_corrupted_state(&self) -> bool {
        self.kind() == Some(Kind::PersistentStateCorrupted)
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Failure::Tor { kind, detail } => write!(f, "{detail} ({})", kind.name()),
            Failure::Closed => f.write_str("the Tor client ended"),
            Failure::Full(bound) => write!(f, "the Tor client is at its bound of {bound}"),
            Failure::Net(error) => write!(f, "{error}"),
            Failure::NoDirectory => {
                f.write_str("the platform has no data or cache directory: pass the directories")
            }
        }
    }
}

impl std::error::Error for Failure {}
