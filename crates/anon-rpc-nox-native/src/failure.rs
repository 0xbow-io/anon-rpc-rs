use std::fmt;

use anon_rpc_nox::kind::{Error, Kind};
use poll_loop::NetError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    Nox { kind: Kind, detail: String },
    Closed,
    Full(&'static str),
    Net(NetError),
    NoDirectory,
    ClientsOutOfRange,
}

impl Failure {
    pub(crate) fn nox(kind: Kind, detail: impl Into<String>) -> Failure {
        Failure::Nox {
            kind,
            detail: detail.into(),
        }
    }

    pub fn kind(&self) -> Option<Kind> {
        match self {
            Failure::Nox { kind, .. } => Some(*kind),
            Failure::Closed
            | Failure::Full(_)
            | Failure::Net(_)
            | Failure::NoDirectory
            | Failure::ClientsOutOfRange => None,
        }
    }

    pub fn nox_kind(&self) -> Option<&'static str> {
        self.kind().map(Kind::name)
    }
}

impl From<Error> for Failure {
    fn from(error: Error) -> Failure {
        Failure::nox(error.kind, error.detail)
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Failure::Nox { kind, detail } => {
                write!(f, "{detail} on the Nox demo network ({})", kind.name())
            }
            Failure::Closed => f.write_str("the Nox demo network client ended"),
            Failure::Full(bound) => {
                write!(f, "the Nox demo network client is at its bound of {bound}")
            }
            Failure::Net(error) => write!(f, "{error}"),
            Failure::ClientsOutOfRange => {
                f.write_str("the Nox demo network client count must be 1 to CLIENTS_MAX")
            }
            Failure::NoDirectory => {
                f.write_str("the platform has no data or cache directory: pass the directories")
            }
        }
    }
}

impl std::error::Error for Failure {}
