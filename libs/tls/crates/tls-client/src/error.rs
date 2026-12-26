use core::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AlertDescription {
    CloseNotify,
    UnexpectedMessage,
    BadRecordMac,
    RecordOverflow,
    HandshakeFailure,
    BadCertificate,
    UnsupportedCertificate,
    CertificateRevoked,
    CertificateExpired,
    CertificateUnknown,
    IllegalParameter,
    UnknownCa,
    AccessDenied,
    DecodeError,
    DecryptError,
    ProtocolVersion,
    InsufficientSecurity,
    InternalError,
    InappropriateFallback,
    UserCanceled,
    MissingExtension,
    UnsupportedExtension,
    UnrecognizedName,
    BadCertificateStatusResponse,
    UnknownPskIdentity,
    CertificateRequired,
    GeneralError,
    NoApplicationProtocol,
    Unknown(u8),
}

impl AlertDescription {
    pub fn code(self) -> u8 {
        match self {
            Self::CloseNotify => 0,
            Self::UnexpectedMessage => 10,
            Self::BadRecordMac => 20,
            Self::RecordOverflow => 22,
            Self::HandshakeFailure => 40,
            Self::BadCertificate => 42,
            Self::UnsupportedCertificate => 43,
            Self::CertificateRevoked => 44,
            Self::CertificateExpired => 45,
            Self::CertificateUnknown => 46,
            Self::IllegalParameter => 47,
            Self::UnknownCa => 48,
            Self::AccessDenied => 49,
            Self::DecodeError => 50,
            Self::DecryptError => 51,
            Self::ProtocolVersion => 70,
            Self::InsufficientSecurity => 71,
            Self::InternalError => 80,
            Self::InappropriateFallback => 86,
            Self::UserCanceled => 90,
            Self::MissingExtension => 109,
            Self::UnsupportedExtension => 110,
            Self::UnrecognizedName => 112,
            Self::BadCertificateStatusResponse => 113,
            Self::UnknownPskIdentity => 115,
            Self::CertificateRequired => 116,
            Self::GeneralError => 117,
            Self::NoApplicationProtocol => 120,
            Self::Unknown(c) => c,
        }
    }

    pub fn from_code(c: u8) -> Self {
        match c {
            0 => Self::CloseNotify,
            10 => Self::UnexpectedMessage,
            20 => Self::BadRecordMac,
            22 => Self::RecordOverflow,
            40 => Self::HandshakeFailure,
            42 => Self::BadCertificate,
            43 => Self::UnsupportedCertificate,
            44 => Self::CertificateRevoked,
            45 => Self::CertificateExpired,
            46 => Self::CertificateUnknown,
            47 => Self::IllegalParameter,
            48 => Self::UnknownCa,
            49 => Self::AccessDenied,
            50 => Self::DecodeError,
            51 => Self::DecryptError,
            70 => Self::ProtocolVersion,
            71 => Self::InsufficientSecurity,
            80 => Self::InternalError,
            86 => Self::InappropriateFallback,
            90 => Self::UserCanceled,
            109 => Self::MissingExtension,
            110 => Self::UnsupportedExtension,
            112 => Self::UnrecognizedName,
            113 => Self::BadCertificateStatusResponse,
            115 => Self::UnknownPskIdentity,
            116 => Self::CertificateRequired,
            117 => Self::GeneralError,
            120 => Self::NoApplicationProtocol,
            _ => Self::Unknown(c),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::CloseNotify => "close_notify",
            Self::UnexpectedMessage => "unexpected_message",
            Self::BadRecordMac => "bad_record_mac",
            Self::RecordOverflow => "record_overflow",
            Self::HandshakeFailure => "handshake_failure",
            Self::BadCertificate => "bad_certificate",
            Self::UnsupportedCertificate => "unsupported_certificate",
            Self::CertificateRevoked => "certificate_revoked",
            Self::CertificateExpired => "certificate_expired",
            Self::CertificateUnknown => "certificate_unknown",
            Self::IllegalParameter => "illegal_parameter",
            Self::UnknownCa => "unknown_ca",
            Self::AccessDenied => "access_denied",
            Self::DecodeError => "decode_error",
            Self::DecryptError => "decrypt_error",
            Self::ProtocolVersion => "protocol_version",
            Self::InsufficientSecurity => "insufficient_security",
            Self::InternalError => "internal_error",
            Self::InappropriateFallback => "inappropriate_fallback",
            Self::UserCanceled => "user_canceled",
            Self::MissingExtension => "missing_extension",
            Self::UnsupportedExtension => "unsupported_extension",
            Self::UnrecognizedName => "unrecognized_name",
            Self::BadCertificateStatusResponse => "bad_certificate_status_response",
            Self::UnknownPskIdentity => "unknown_psk_identity",
            Self::CertificateRequired => "certificate_required",
            Self::GeneralError => "general_error",
            Self::NoApplicationProtocol => "no_application_protocol",
            Self::Unknown(_) => "unknown",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Decode,
    TrailingBytes,
    UnexpectedMessage,
    UnexpectedRecord,
    RecordOverflow,
    RecordMac,
    NoContentType,
    EmptyRecord,
    SplitAcrossKeyChange,
    ChangeCipherSpec,
    SessionIdEcho,
    CipherSuite,
    Compression,
    Version,
    SelectedVersion,
    UnofferedExtension,
    DuplicateExtension,
    RetryGroup,
    RetryNoChange,
    SecondRetry,
    RetryMismatch,
    KeyShareGroup,
    MissingKeyShare,
    PreSharedKey,
    KeyShare,
    ZeroSharedSecret,
    Decapsulation,
    Finished,
    SignatureScheme,
    Signature,
    NoCertificate,
    RequestContext,
    MissingSignatureAlgorithms,
    KeyUpdateRequest,
    ApplicationProtocol,
    Provider,
    Certificate,
    Closed,
    ExtendedMasterSecret,
    Renegotiation,
    PointFormat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    HandshakeMessage,
    Certificates,
    Extensions,
    ChangeCipherSpec,
    EmptyRecords,
    PostHandshakeMessages,
    Sequence,
    KeyUpdates,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Local(AlertDescription, Reason),
    Peer(AlertDescription),
    Certificate(AlertDescription, x509_verify::Error),
    Bound(AlertDescription, Bound),
    Provider,
    BufferFull,
    Closed,
    Config,
}

impl Error {
    pub fn alert(&self) -> Option<AlertDescription> {
        match *self {
            Self::Local(a, _) | Self::Certificate(a, _) | Self::Bound(a, _) => Some(a),
            Self::Provider => Some(AlertDescription::InternalError),
            Self::Peer(_) | Self::BufferFull | Self::Closed | Self::Config => None,
        }
    }

    pub(crate) const fn decode() -> Self {
        Self::Local(AlertDescription::DecodeError, Reason::Decode)
    }

    pub(crate) const fn illegal(reason: Reason) -> Self {
        Self::Local(AlertDescription::IllegalParameter, reason)
    }

    pub(crate) const fn unexpected() -> Self {
        Self::Local(
            AlertDescription::UnexpectedMessage,
            Reason::UnexpectedMessage,
        )
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Local(a, r) => write!(f, "refused the server ({}): {r:?}", a.name()),
            Self::Peer(a) => write!(f, "the server sent alert {}", a.name()),
            Self::Certificate(a, e) => write!(f, "certificate refused ({}): {e:?}", a.name()),
            Self::Bound(a, b) => write!(f, "bound {b:?} reached ({})", a.name()),
            Self::Provider => f.write_str("a crypto provider call failed"),
            Self::BufferFull => f.write_str("the send buffer is full"),
            Self::Closed => f.write_str("the connection is closed"),
            Self::Config => f.write_str("the configuration is unusable"),
        }
    }
}

impl core::error::Error for Error {}
