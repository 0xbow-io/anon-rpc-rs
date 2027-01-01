use std::fmt;

use anon_rpc_nym::kind::Kind;
use poll_loop::NetError;

use crate::bounds::CLIENTS_MAX;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    Nym { kind: Kind, detail: String },
    Closed,
    Full(&'static str),
    Net(NetError),
    NoDirectory,
    ClientsOutOfRange,
}

impl Failure {
    pub(crate) fn nym(kind: Kind, detail: impl Into<String>) -> Failure {
        Failure::Nym {
            kind,
            detail: detail.into(),
        }
    }

    pub fn kind(&self) -> Option<Kind> {
        match self {
            Failure::Nym { kind, .. } => Some(*kind),
            Failure::Closed
            | Failure::Full(_)
            | Failure::Net(_)
            | Failure::NoDirectory
            | Failure::ClientsOutOfRange => None,
        }
    }

    pub fn nym_kind(&self) -> Option<&'static str> {
        match self {
            Failure::Net(_) => Some(Kind::LocalNetworkError.name()),
            _ => self.kind().map(Kind::name),
        }
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Failure::Nym { kind, detail } => write!(f, "{detail} ({})", kind.name()),
            Failure::Closed => f.write_str("the Nym client was closed"),
            Failure::Full(bound) => write!(f, "the Nym client is at its bound of {bound}"),
            Failure::Net(error) => write!(f, "{error}"),
            Failure::NoDirectory => {
                f.write_str("the platform has no data or cache directory: pass the directories")
            }
            Failure::ClientsOutOfRange => {
                write!(f, "maxClients must be between 1 and {CLIENTS_MAX}")
            }
        }
    }
}

impl std::error::Error for Failure {}
