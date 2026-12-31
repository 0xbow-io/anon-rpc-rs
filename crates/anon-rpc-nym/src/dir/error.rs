use super::ics23::ProofFault;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirKind {
    DirectoryUnavailable,
    DirectoryUntrusted,
    DirectoryStale,
    ClockSkew,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    DirectorySnapshot,
    PerformanceSnapshot,
    Records,
    NodeIdentities,
    PerformanceRecords,
    Proof,
    Cache,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirError {
    SignersSilent,
    SourceFailed { part: Part, status: u16 },
    Malformed(Part),
    TooLarge(Part),
    Incomplete(Part),
    UnknownResponse,
    NoQuorum,
    SignersDisagree,
    OutOfScope,
    HeightMismatch(Part),
    Accumulator(Part),
    NodeIdentitiesHash,
    Proof { key: ProvenKey, fault: ProofFault },
    RewardedSetInconsistent,
    OlderThanHeld,
    Expired,
    ClockBehind,
    CacheVersion,
    CacheDamaged,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProvenKey {
    ActiveRoles,
    RolesMetadata,
    Role(u8),
    KeyRotation,
    Interval,
}

impl DirError {
    pub const fn kind(self) -> DirKind {
        match self {
            Self::SignersSilent
            | Self::SourceFailed { .. }
            | Self::Malformed(_)
            | Self::TooLarge(_)
            | Self::Incomplete(_)
            | Self::UnknownResponse
            | Self::CacheVersion
            | Self::CacheDamaged => DirKind::DirectoryUnavailable,
            Self::NoQuorum
            | Self::SignersDisagree
            | Self::OutOfScope
            | Self::HeightMismatch(_)
            | Self::Accumulator(_)
            | Self::NodeIdentitiesHash
            | Self::Proof { .. }
            | Self::RewardedSetInconsistent => DirKind::DirectoryUntrusted,
            Self::OlderThanHeld | Self::Expired => DirKind::DirectoryStale,
            Self::ClockBehind => DirKind::ClockSkew,
        }
    }
}

impl core::fmt::Display for DirError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let text = match self {
            Self::SignersSilent => "fewer than two directory signers answered",
            Self::SourceFailed { .. } => "a directory source answered with an error",
            Self::Malformed(_) => "a directory response could not be read",
            Self::TooLarge(_) => "a directory response passed its size bound",
            Self::Incomplete(_) => "a directory source withheld part of the directory",
            Self::UnknownResponse => "a response matched no request",
            Self::NoQuorum => "no two directory signers signed the same snapshot",
            Self::SignersDisagree => "two directory signers signed different snapshots",
            Self::OutOfScope => "a snapshot names another chain or contract",
            Self::HeightMismatch(_) => "a directory response is labelled with another height",
            Self::Accumulator(_) => "the records do not recompute to the signed accumulator",
            Self::NodeIdentitiesHash => "the node identities do not hash to the signed value",
            Self::Proof { .. } => "a rewarded set proof failed",
            Self::RewardedSetInconsistent => "the proven rewarded set is inconsistent",
            Self::OlderThanHeld => "the signed snapshot is older than the directory held",
            Self::Expired => "the directory held is past its validity window",
            Self::ClockBehind => "the device clock is behind the signed epoch",
            Self::CacheVersion => "the cached directory has another version",
            Self::CacheDamaged => "the cached directory is damaged",
        };
        f.write_str(text)
    }
}

impl core::error::Error for DirError {}
