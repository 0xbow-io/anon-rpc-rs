use crate::dirclient::HeadError;
use crate::kind::Kind;
use crate::onion::address::AddressError;
use crate::onion::choose::{AttemptFailure, ChooseError, FetchFailure};
use crate::onion::desc::DescError;
use crate::onion::ntor::NtorError;
use crate::onion::rend::RendError;

const HTTP_NOT_FOUND: u16 = 404;

impl AddressError {
    pub fn kind(&self) -> Kind {
        Kind::InvalidStreamTarget
    }
}

impl ChooseError {
    pub fn kind(&self) -> Kind {
        match self {
            Self::NoUsableHsDirs => Kind::OnionServiceConnectionFailed,
        }
    }
}

impl DescError {
    pub fn kind(&self) -> Kind {
        match self {
            Self::OuterParsing(_) | Self::WrongBlindedKey | Self::OuterValidation => {
                Kind::TorProtocolViolation
            }
            Self::MissingClientAuth => Kind::OnionServiceMissingClientAuth,
            Self::TooLong
            | Self::NotUtf8
            | Self::DecryptionFailed
            | Self::InnerParsing(_)
            | Self::InnerValidation
            | Self::OutsideValidityPeriod
            | Self::ParameterMismatch => Kind::OnionServiceProtocolViolation,
        }
    }
}

impl NtorError {
    pub fn kind(&self) -> Kind {
        Kind::TorProtocolViolation
    }
}

impl RendError {
    pub fn kind(&self) -> Kind {
        Kind::OnionServiceProtocolViolation
    }
}

impl FetchFailure {
    pub(crate) fn rank(self) -> u8 {
        match self {
            Self::Timeout => 0,
            Self::Circuit(_) => 1,
            Self::Stream(_) => 2,
            Self::HttpStatus(_)
            | Self::Head(_)
            | Self::Descriptor(DescError::TooLong | DescError::NotUtf8) => 3,
            Self::Descriptor(DescError::ParameterMismatch) => 4,
            Self::Descriptor(DescError::OutsideValidityPeriod) => 5,
            Self::Descriptor(_) => 6,
        }
    }

    pub fn kind(self) -> Kind {
        match self {
            Self::Timeout => Kind::TorNetworkTimeout,
            Self::Circuit(kind) | Self::Stream(kind) => kind,
            Self::HttpStatus(HTTP_NOT_FOUND) if !sim_canary!("client-onion-not-found-kind") => {
                Kind::OnionServiceNotFound
            }
            Self::HttpStatus(_) => Kind::TorDirectoryError,
            Self::Head(HeadError::TooLong) => Kind::OnionServiceProtocolViolation,
            Self::Head(_) => Kind::TorProtocolViolation,
            Self::Descriptor(error) => error.kind(),
        }
    }
}

impl AttemptFailure {
    pub(crate) fn rank(&self) -> u8 {
        match self {
            Self::UnusableIntro(_) => 0,
            Self::RendezvousCircuitObtain(..) => 1,
            Self::RendezvousEstablishTimeout => 2,
            Self::RendezvousEstablish(_) => 3,
            Self::IntroductionCircuitObtain(..) => 4,
            Self::IntroductionExchange(_) => 5,
            Self::IntroductionFailed(_) => 6,
            Self::IntroductionTimeout => 7,
            Self::RendezvousCompletionTimeout => 8,
            Self::RendezvousCompletionCircuitError(_) => 9,
            Self::RendezvousCompletionHandshake => 10,
        }
    }

    pub fn kind(&self) -> Kind {
        match self {
            Self::UnusableIntro(error) => error.kind(),
            Self::RendezvousCircuitObtain(kind, _)
            | Self::RendezvousEstablish(kind)
            | Self::IntroductionCircuitObtain(kind, _)
            | Self::IntroductionExchange(kind)
            | Self::RendezvousCompletionCircuitError(kind) => *kind,
            Self::RendezvousEstablishTimeout | Self::IntroductionTimeout => Kind::TorNetworkTimeout,
            Self::IntroductionFailed(_) => Kind::OnionServiceConnectionFailed,
            Self::RendezvousCompletionTimeout => Kind::RemoteNetworkTimeout,
            Self::RendezvousCompletionHandshake => NtorError::Refused.kind(),
        }
    }
}
