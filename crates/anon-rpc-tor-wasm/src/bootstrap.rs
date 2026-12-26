use alloc::rc::Rc;
use alloc::vec::Vec;
use core::ops::Range;

use anon_rpc_tor::dir::{Lifetime, ParseError};

use crate::zip::{self, ZipError};

pub const ARCHIVE_PACKED_LEN_MAX: usize = 32 << 20;
pub const ARCHIVE_LEN_MAX: u32 = 64 << 20;
pub const CONSENSUS_NAME: &str = "bootstrap/consensus-microdesc.txt";
pub const CERTS_NAME: &str = "bootstrap/authority-certs.txt";
pub const MICRODESCS_NAME: &str = "bootstrap/microdescs.txt";

const _: () = assert!(ARCHIVE_PACKED_LEN_MAX <= ARCHIVE_LEN_MAX as usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootstrapError {
    PackedTooLarge,
    ArchiveTooLarge,
    Zstd,
    Zip(ZipError),
    Missing(&'static str),
    Utf8(&'static str),
    Lifetime(ParseError),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Summary {
    pub valid_after_s: i64,
    pub fresh_until_s: i64,
    pub valid_until_s: i64,
    pub archive_len: u32,
}

#[derive(Debug)]
enum Held {
    Archive {
        archive: Vec<u8>,
        consensus: Range<usize>,
        certs: Range<usize>,
        microdescs: Range<usize>,
    },
    Parts {
        consensus: Vec<u8>,
        certs: Vec<u8>,
        microdescs: Vec<u8>,
    },
}

#[derive(Debug)]
pub struct Directory {
    held: Held,
    pub summary: Summary,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    Consensus,
    Certs,
    Microdescs,
}

#[derive(Debug)]
pub struct Parts {
    pub consensus: Vec<u8>,
    pub certs: Vec<u8>,
    pub microdescs: Vec<u8>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Shared {
    archive: Rc<Vec<u8>>,
    range: Range<usize>,
}

impl core::fmt::Debug for Shared {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Shared")
            .field("range", &self.range)
            .finish_non_exhaustive()
    }
}

impl Shared {
    pub fn bytes(&self) -> &[u8] {
        self.archive.get(self.range.clone()).unwrap_or_default()
    }
}

#[derive(Debug)]
pub enum Body {
    Owned(Vec<u8>),
    Shared(Shared),
}

impl Body {
    pub fn bytes(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Shared(shared) => shared.bytes(),
        }
    }

    #[must_use]
    pub fn into_owned(self) -> Self {
        match self {
            Self::Owned(bytes) => Self::Owned(bytes),
            Self::Shared(shared) => Self::Owned(shared.bytes().to_vec()),
        }
    }
}

#[derive(Debug)]
pub struct Documents {
    pub consensus: Body,
    pub certs: Body,
    pub microdescs: Body,
}

impl Directory {
    pub fn from_parts(parts: Parts) -> Result<Self, BootstrapError> {
        let consensus_text = core::str::from_utf8(&parts.consensus)
            .map_err(|_| BootstrapError::Utf8(CONSENSUS_NAME))?;
        let lifetime = Lifetime::parse(consensus_text).map_err(BootstrapError::Lifetime)?;
        let total = parts.consensus.len() + parts.certs.len() + parts.microdescs.len();
        let archive_len = u32::try_from(total)
            .ok()
            .filter(|&len| len <= ARCHIVE_LEN_MAX)
            .ok_or(BootstrapError::ArchiveTooLarge)?;
        Ok(Self {
            held: Held::Parts {
                consensus: parts.consensus,
                certs: parts.certs,
                microdescs: parts.microdescs,
            },
            summary: summary(&lifetime, archive_len),
        })
    }

    pub fn is_archive(&self) -> bool {
        matches!(self.held, Held::Archive { .. })
    }

    pub fn part(&self, part: Part) -> &[u8] {
        match &self.held {
            Held::Archive {
                archive,
                consensus,
                certs,
                microdescs,
            } => {
                let range = match part {
                    Part::Consensus => consensus,
                    Part::Certs => certs,
                    Part::Microdescs => microdescs,
                };
                archive.get(range.clone()).unwrap_or_default()
            }
            Held::Parts {
                consensus,
                certs,
                microdescs,
            } => match part {
                Part::Consensus => consensus,
                Part::Certs => certs,
                Part::Microdescs => microdescs,
            },
        }
    }

    pub fn take(&mut self, part: Part) -> Vec<u8> {
        let Held::Parts {
            consensus,
            certs,
            microdescs,
        } = &mut self.held
        else {
            return self.part(part).to_vec();
        };
        core::mem::take(match part {
            Part::Consensus => consensus,
            Part::Certs => certs,
            Part::Microdescs => microdescs,
        })
    }

    pub fn into_documents(self) -> Documents {
        match self.held {
            Held::Archive {
                archive,
                consensus,
                certs,
                microdescs,
            } => {
                let archive = Rc::new(archive);
                let shared = |range: Range<usize>| {
                    Body::Shared(Shared {
                        archive: Rc::clone(&archive),
                        range,
                    })
                };
                Documents {
                    consensus: shared(consensus),
                    certs: shared(certs),
                    microdescs: shared(microdescs),
                }
            }
            Held::Parts {
                consensus,
                certs,
                microdescs,
            } => Documents {
                consensus: Body::Owned(consensus),
                certs: Body::Owned(certs),
                microdescs: Body::Owned(microdescs),
            },
        }
    }
}

fn summary(lifetime: &Lifetime, archive_len: u32) -> Summary {
    Summary {
        valid_after_s: lifetime.valid_after_s,
        fresh_until_s: lifetime.fresh_until_s,
        valid_until_s: lifetime.valid_until_s,
        archive_len,
    }
}

pub fn unpack(packed: &[u8], archive_len: u32) -> Result<Vec<u8>, BootstrapError> {
    if packed.len() > ARCHIVE_PACKED_LEN_MAX {
        return Err(BootstrapError::PackedTooLarge);
    }
    if archive_len > ARCHIVE_LEN_MAX {
        return Err(BootstrapError::ArchiveTooLarge);
    }
    let len = usize::try_from(archive_len).map_err(|_| BootstrapError::ArchiveTooLarge)?;
    let (archive, rest) = zstd_decoder::decode(packed, len, u64::from(ARCHIVE_LEN_MAX))
        .map_err(|_| BootstrapError::Zstd)?;
    if !rest.is_empty() {
        return Err(BootstrapError::Zstd);
    }
    assert!(archive.len() == len, "a decoded frame fills its length");
    Ok(archive)
}

fn text<'a>(
    entries: &[zip::Entry<'a>],
    name: &'static str,
) -> Result<(&'a [u8], Range<usize>), BootstrapError> {
    let entry = zip::find(entries, name).ok_or(BootstrapError::Missing(name))?;
    Ok((entry.data, entry.data_at..entry.data_at + entry.data.len()))
}

pub fn open(archive: Vec<u8>) -> Result<Directory, BootstrapError> {
    let archive_len = u32::try_from(archive.len())
        .ok()
        .filter(|&len| len <= ARCHIVE_LEN_MAX)
        .ok_or(BootstrapError::ArchiveTooLarge)?;
    let entries = zip::entries(&archive).map_err(BootstrapError::Zip)?;
    let (consensus_bytes, consensus) = text(&entries, CONSENSUS_NAME)?;
    let (_, certs) = text(&entries, CERTS_NAME)?;
    let (_, microdescs) = text(&entries, MICRODESCS_NAME)?;
    let consensus_text =
        core::str::from_utf8(consensus_bytes).map_err(|_| BootstrapError::Utf8(CONSENSUS_NAME))?;
    let lifetime = Lifetime::parse(consensus_text).map_err(BootstrapError::Lifetime)?;
    drop(entries);
    Ok(Directory {
        held: Held::Archive {
            archive,
            consensus,
            certs,
            microdescs,
        },
        summary: summary(&lifetime, archive_len),
    })
}
