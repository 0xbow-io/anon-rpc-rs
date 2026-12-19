use tls_client::{CipherSuite, NamedGroup};

use crate::fixtures::{Clock, GROUPS, KINDS, UNTRUSTED, WRONG_NAME};
use crate::input::Input;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Mutation {
    None,
    SessionId,
    SuiteUnoffered,
    VersionMissing,
    VersionTls12,
    Downgrade,
    Compression,
    ShareGroup,
    ShareLength,
    ShareFlip,
    ShAlpn,
    ShDuplicate,
    ShUnknown,
    EeKeyShare,
    EeUnknown,
    EeAlpnUnoffered,
    EeAlpnTwo,
    EeSupportedGroups,
    CertRequest,
    CertFlip,
    CertEmpty,
    CertEntryExt,
    CertContext,
    CertWrongName,
    CertUntrusted,
    CvScheme,
    CvFlip,
    FinFlip,
    FinShort,
    SplitTiny,
    Padding,
    DoubleCcs,
    CcsLate,
    EmptyAppData,
    EmptyHandshake,
    AppDataEarly,
    WrongType,
    AlertInject,
    CloseEarly,
    FinishedPlusNst,
    HrrSameGroup,
    HrrNoChange,
    HrrCookie,
    HrrUnoffered,
    HrrSuiteSwitch,
    SecondHrr,
    HrrUnknown,
    NstAfter,
    NstEmpty,
    KeyUpdate,
    KeyUpdateBad,
    CloseAfter,
    ShLegacyVersion,
    CertExpired,
    CertNotYetValid,
    HrrJoined,
    WarningAlert,
    CcsBound,
}

impl Mutation {
    pub const ALL: [Self; 58] = [
        Self::None,
        Self::SessionId,
        Self::SuiteUnoffered,
        Self::VersionMissing,
        Self::VersionTls12,
        Self::Downgrade,
        Self::Compression,
        Self::ShareGroup,
        Self::ShareLength,
        Self::ShareFlip,
        Self::ShAlpn,
        Self::ShDuplicate,
        Self::ShUnknown,
        Self::EeKeyShare,
        Self::EeUnknown,
        Self::EeAlpnUnoffered,
        Self::EeAlpnTwo,
        Self::EeSupportedGroups,
        Self::CertRequest,
        Self::CertFlip,
        Self::CertEmpty,
        Self::CertEntryExt,
        Self::CertContext,
        Self::CertWrongName,
        Self::CertUntrusted,
        Self::CvScheme,
        Self::CvFlip,
        Self::FinFlip,
        Self::FinShort,
        Self::SplitTiny,
        Self::Padding,
        Self::DoubleCcs,
        Self::CcsLate,
        Self::EmptyAppData,
        Self::EmptyHandshake,
        Self::AppDataEarly,
        Self::WrongType,
        Self::AlertInject,
        Self::CloseEarly,
        Self::FinishedPlusNst,
        Self::HrrSameGroup,
        Self::HrrNoChange,
        Self::HrrCookie,
        Self::HrrUnoffered,
        Self::HrrSuiteSwitch,
        Self::SecondHrr,
        Self::HrrUnknown,
        Self::NstAfter,
        Self::NstEmpty,
        Self::KeyUpdate,
        Self::KeyUpdateBad,
        Self::CloseAfter,
        Self::ShLegacyVersion,
        Self::CertExpired,
        Self::CertNotYetValid,
        Self::HrrJoined,
        Self::WarningAlert,
        Self::CcsBound,
    ];

    pub fn retries(self) -> bool {
        matches!(
            self,
            Self::HrrSameGroup
                | Self::HrrNoChange
                | Self::HrrCookie
                | Self::HrrUnoffered
                | Self::HrrSuiteSwitch
                | Self::SecondHrr
                | Self::HrrUnknown
                | Self::HrrJoined
        )
    }

    pub fn index(self) -> usize {
        Self::ALL
            .iter()
            .position(|m| *m == self)
            .expect("every mutation is listed")
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Scenario {
    pub suite: CipherSuite,
    pub group: NamedGroup,
    pub presented: usize,
    pub anchor: usize,
    pub alpn: bool,
    pub ccs: bool,
    pub mutation: Mutation,
    pub time: Clock,
    pub at: u16,
    pub value: u8,
}

const UNCHANGED_BELOW: u8 = 48;

impl Scenario {
    pub fn read(input: &mut Input<'_>) -> Self {
        let suite = CipherSuite::ALL[input.below(CipherSuite::ALL.len())];
        let group = GROUPS[input.below(GROUPS.len())];
        let kind = input.below(KINDS);
        let alpn = input.byte() < 192;
        let ccs = input.byte() < 128;
        let m = input.byte();
        let mutation = if m < UNCHANGED_BELOW {
            Mutation::None
        } else {
            Mutation::ALL[usize::from(m) % Mutation::ALL.len()]
        };
        let (presented, anchor) = match mutation {
            Mutation::CertWrongName => (WRONG_NAME, WRONG_NAME),
            Mutation::CertUntrusted => (UNTRUSTED, 1),
            _ => (kind, kind),
        };
        let time = match mutation {
            Mutation::CertExpired => Clock::Expired,
            Mutation::CertNotYetValid => Clock::Early,
            _ => Clock::Now,
        };
        Self {
            suite,
            group,
            presented,
            anchor,
            alpn,
            ccs,
            mutation,
            time,
            at: input.u16(),
            value: input.byte() | 1,
        }
    }

    pub fn retries(&self) -> bool {
        self.group != GROUPS[0] || self.mutation.retries()
    }
}
