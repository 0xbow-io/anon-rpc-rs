use crate::der::DerError;
use rsa_verify::x509::{AlgorithmError, ParamsError, UseError};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Der(DerError),
    Version,
    SignatureAlgorithmMismatch,
    EmptyRdn,
    EmptyList,
    DuplicateExtension,
    PathLenNegative,
    KeyUsageEmpty,
    IpAddressLength,
    IpMask,
    NameConstraintsEmpty,
    NameConstraintsMinMax,
    DnsConstraintMalformed,
    Ia5String,
    UnsupportedAlgorithm,
    AlgorithmParameters,
    AlgorithmMismatch,
    PublicKeyEncoding,
    RsaKeyPolicy,
    RsaAlgorithm(AlgorithmError),
    RsaUse(UseError),
    BadSignature,
    VersionNotV3,
    NotYetValid,
    Expired,
    IssuerMismatch,
    NameNotPermitted,
    NameExcluded,
    UnsupportedNameConstraint,
    NotCa,
    PathLenExceeded,
    KeyCertSignMissing,
    UnknownCriticalExtension,
    CaUsedAsEndEntity,
    DigitalSignatureMissing,
    ServerAuthMissing,
    HostnameMismatch,
    ReferenceIdentifier,
    UnknownIssuer,
    PathBudget,
    NameConstraintBudget,
    MtcAlgorithm,
    MtcProofEncoding,
    MtcSerial,
    MtcRevoked,
    MtcIssuer,
    MtcEntryTooLarge,
    MtcInclusionProof,
    MtcSubtreeHash,
    MtcCosigners,
}

impl From<DerError> for Error {
    fn from(e: DerError) -> Self {
        Self::Der(e)
    }
}

impl Error {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Der(_) => "der",
            Self::Version => "version",
            Self::SignatureAlgorithmMismatch => "signatureAlgorithmMismatch",
            Self::EmptyRdn => "emptyRdn",
            Self::EmptyList => "emptyList",
            Self::DuplicateExtension => "duplicateExtension",
            Self::PathLenNegative => "pathLenNegative",
            Self::KeyUsageEmpty => "keyUsageEmpty",
            Self::IpAddressLength => "ipAddressLength",
            Self::IpMask => "ipMask",
            Self::NameConstraintsEmpty => "nameConstraintsEmpty",
            Self::NameConstraintsMinMax => "nameConstraintsMinMax",
            Self::DnsConstraintMalformed => "dnsConstraintMalformed",
            Self::Ia5String => "ia5String",
            Self::UnsupportedAlgorithm => "unsupportedAlgorithm",
            Self::AlgorithmParameters => "algorithmParameters",
            Self::AlgorithmMismatch => "algorithmMismatch",
            Self::PublicKeyEncoding => "publicKeyEncoding",
            Self::RsaKeyPolicy => "rsaKeyPolicy",
            Self::RsaAlgorithm(_) => "rsaAlgorithm",
            Self::RsaUse(_) => "rsaUse",
            Self::BadSignature => "badSignature",
            Self::VersionNotV3 => "versionNotV3",
            Self::NotYetValid => "notYetValid",
            Self::Expired => "expired",
            Self::IssuerMismatch => "issuerMismatch",
            Self::NameNotPermitted => "nameNotPermitted",
            Self::NameExcluded => "nameExcluded",
            Self::UnsupportedNameConstraint => "unsupportedNameConstraint",
            Self::NotCa => "notCa",
            Self::PathLenExceeded => "pathLenExceeded",
            Self::KeyCertSignMissing => "keyCertSignMissing",
            Self::UnknownCriticalExtension => "unknownCriticalExtension",
            Self::CaUsedAsEndEntity => "caUsedAsEndEntity",
            Self::DigitalSignatureMissing => "digitalSignatureMissing",
            Self::ServerAuthMissing => "serverAuthMissing",
            Self::HostnameMismatch => "hostnameMismatch",
            Self::ReferenceIdentifier => "referenceIdentifier",
            Self::UnknownIssuer => "unknownIssuer",
            Self::PathBudget => "pathBudget",
            Self::NameConstraintBudget => "nameConstraintBudget",
            Self::MtcAlgorithm => "mtcAlgorithm",
            Self::MtcProofEncoding => "mtcProofEncoding",
            Self::MtcSerial => "mtcSerial",
            Self::MtcRevoked => "mtcRevoked",
            Self::MtcIssuer => "mtcIssuer",
            Self::MtcEntryTooLarge => "mtcEntryTooLarge",
            Self::MtcInclusionProof => "mtcInclusionProof",
            Self::MtcSubtreeHash => "mtcSubtreeHash",
            Self::MtcCosigners => "mtcCosigners",
        }
    }

    pub const fn detail(self) -> (Option<&'static str>, Option<&'static str>) {
        match self {
            Self::Der(e) => (Some(e.name()), None),
            Self::RsaAlgorithm(e) => match e {
                AlgorithmError::UnknownAlgorithm => (Some("unknownAlgorithm"), None),
                AlgorithmError::Parameters => (Some("parameters"), None),
                AlgorithmError::Pss(p) => (Some("pss"), Some(params_error_name(p))),
            },
            Self::RsaUse(e) => (Some(use_error_name(e)), None),
            _ => (None, None),
        }
    }
}

const fn params_error_name(e: ParamsError) -> &'static str {
    match e {
        ParamsError::HashUnknown => "hashUnknown",
        ParamsError::HashParameters => "hashParameters",
        ParamsError::MaskGenUnknown => "maskGenUnknown",
        ParamsError::MaskGenParameters => "maskGenParameters",
        ParamsError::SaltLengthNegative => "saltLengthNegative",
        ParamsError::TrailerField => "trailerField",
    }
}

const fn use_error_name(e: UseError) -> &'static str {
    match e {
        UseError::PssKeyOnly => "pssKeyOnly",
        UseError::HashDiffers => "hashDiffers",
        UseError::MgfHashDiffers => "mgfHashDiffers",
        UseError::SaltLengthShorter => "saltLengthShorter",
    }
}
