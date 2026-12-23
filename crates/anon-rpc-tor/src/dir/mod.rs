mod args;
mod authcert;
mod authority;
mod consensus;
mod der;
mod fallback;
mod lex;
mod microdesc;
mod protover;
mod time;

pub use authcert::{AuthCert, VerifiedAuthCert, authcerts};
pub use authority::{
    AUTHORITIES, Authority, FALLBACK_DIRS, FALLBACK_DIRS_GENERATED, FALLBACK_DIRS_SOURCE,
    FallbackDir,
};
pub use consensus::{
    Authority as ConsensusAuthority, Consensus, DigestAlgorithm, DirSource, Lifetime, RouterStatus,
    SharedRandom, Signature, Weight, flags,
};
pub use lex::{Document, Documents, Item, Lexer};
pub use microdesc::{FamilyId, MD_DIGEST_LEN, Microdesc, PortPolicy, microdesc_digest, microdescs};
pub use protover::{ProtoKind, Protocols};

pub use args::Params;
pub(crate) use time::parse as parse_time;

pub(crate) const CONSENSUS_LEN_MAX: usize = 16 << 20;
pub(crate) const DOCUMENTS_LEN_MAX: usize = 64 << 20;
pub(crate) const RELAYS_MAX: usize = 1 << 16;
pub(crate) const AUTHORITY_ENTRIES_MAX: usize = 64;
pub(crate) const SIGNATURES_MAX: usize = 64;
pub(crate) const FLAGS_MAX: usize = 64;
pub(crate) const PARAMS_MAX: usize = 1024;
pub(crate) const VERSIONS_MAX: usize = 1024;
pub(crate) const UNKNOWN_PROTOCOLS_MAX: usize = 64;
pub(crate) const ADDRESSES_MAX: usize = 64;
pub(crate) const FAMILY_IDS_MAX: usize = 64;
pub(crate) const PORT_RANGES_MAX: usize = 4096;

pub(crate) const PRE_VALID_TOLERANCE_S: i64 = 86_400;
pub(crate) const POST_VALID_TOLERANCE_S: i64 = 3 * 86_400;

const _: () = assert!(CONSENSUS_LEN_MAX <= DOCUMENTS_LEN_MAX);
const _: () = assert!(RELAYS_MAX <= u32::MAX as usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseError {
    Keyword,
    ObjectDelimiters,
    ObjectLabels,
    ObjectMissingFooter,
    UnexpectedObject(&'static str),
    MissingObject(&'static str),
    ObjectLabel(&'static str),
    ObjectData(&'static str),
    EmptyDocument,
    WrongDocumentType,
    MultipleDocuments,
    MissingItem(&'static str),
    RepeatedItem(&'static str),
    MissingArgument(&'static str),
    InvalidArgument(&'static str),
    ExtraArgument(&'static str),
    TooLarge,
    TooMany(&'static str),
    RelaysOutOfOrder,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    UntrustedAuthority,
    IdentityMismatch,
    Key,
    CrossCert,
    Signature,
    NotYetValid,
    Expired,
    InsufficientSignatures { valid: u8, needed: u8 },
}
