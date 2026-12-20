use core::fmt;
use std::io::ErrorKind;

use poll_loop::NetError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TlsError {
    Roots,
    ServerName,
    Entropy,
    Certificate(x509_verify::Error),
    Protocol(tls_client::Error),
    HandshakeBytes,
    Net(NetError),
}

impl TlsError {
    pub fn is_protocol_violation(&self) -> bool {
        match self {
            Self::Certificate(_) | Self::Protocol(_) | Self::HandshakeBytes => true,
            Self::Roots | Self::ServerName | Self::Entropy | Self::Net(_) => false,
        }
    }

    pub(crate) fn from_client(error: tls_client::Error) -> Self {
        match error {
            tls_client::Error::Certificate(_, refusal) => Self::Certificate(refusal),
            tls_client::Error::Provider => Self::Entropy,
            tls_client::Error::Config => Self::ServerName,
            tls_client::Error::Local(..)
            | tls_client::Error::Peer(_)
            | tls_client::Error::Bound(..)
            | tls_client::Error::BufferFull
            | tls_client::Error::Closed => Self::Protocol(error),
        }
    }

    pub(crate) fn truncated() -> Self {
        Self::Net(NetError::Io(ErrorKind::UnexpectedEof))
    }
}

impl From<TlsError> for NetError {
    fn from(error: TlsError) -> Self {
        match error {
            TlsError::Net(error) => error,
            TlsError::Certificate(_) | TlsError::Protocol(_) | TlsError::HandshakeBytes => {
                NetError::Io(ErrorKind::InvalidData)
            }
            TlsError::Roots | TlsError::ServerName => NetError::Io(ErrorKind::InvalidInput),
            TlsError::Entropy => NetError::Io(ErrorKind::Other),
        }
    }
}

impl fmt::Display for TlsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Roots => f.write_str("the root certificates are unusable"),
            Self::ServerName => f.write_str("the server name is not a DNS name or an IP address"),
            Self::Entropy => f.write_str("the network seam gave no random bytes"),
            Self::Certificate(refusal) => write!(f, "the server's certificate: {refusal:?}"),
            Self::Protocol(error) => write!(f, "TLS: {error}"),
            Self::HandshakeBytes => f.write_str("the handshake passed its byte bound"),
            Self::Net(error) => write!(f, "TLS transport: {error}"),
        }
    }
}

impl std::error::Error for TlsError {}
