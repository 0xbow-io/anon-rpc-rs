use crate::{Error, ErrorCode, Value};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name {
    Direct,
    Tor,
    Nym,
    Nox,
}

pub(crate) const KIND_FIELDS: [&str; 3] = ["torKind", "nymKind", "noxKind"];

impl Name {
    pub const fn label(self) -> &'static str {
        match self {
            Name::Direct | Name::Tor => "Tor",
            Name::Nym => "Nym",
            Name::Nox => "Nox",
        }
    }

    pub const fn kind_field(self) -> &'static str {
        match self {
            Name::Direct | Name::Tor => "torKind",
            Name::Nym => "nymKind",
            Name::Nox => "noxKind",
        }
    }

    pub(crate) const fn stall_kind(self) -> &'static str {
        match self {
            Name::Direct | Name::Tor => "RemoteNetworkTimeout",
            Name::Nym | Name::Nox => "StreamTimeout",
        }
    }

    pub(crate) const fn closed_kind(self) -> Option<&'static str> {
        match self {
            Name::Tor => Some("RemoteStreamClosed"),
            Name::Direct | Name::Nym | Name::Nox => None,
        }
    }

    pub(crate) const fn offers_http2(self) -> bool {
        !matches!(self, Name::Nox)
    }

    pub(crate) fn with_kind(self, error: Error, kind: &str) -> Error {
        error.with_details(vec![(self.kind_field().into(), Value::String(kind.into()))])
    }

    pub(crate) fn obsolete(self) -> Error {
        let label = self.label();
        Error::new(
            ErrorCode::Unsupported,
            format!(
                "the {label} network no longer supports this version of the {label} client; update anon-rpc"
            ),
        )
    }
}
