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
pub struct Directory {
    archive: Vec<u8>,
    consensus: Range<usize>,
    certs: Range<usize>,
    microdescs: Range<usize>,
    pub summary: Summary,
}

impl Directory {
    pub fn archive(&self) -> &[u8] {
        &self.archive
    }

    pub fn into_archive(self) -> Vec<u8> {
        self.archive
    }

    fn part(&self, range: &Range<usize>) -> &[u8] {
        self.archive.get(range.clone()).unwrap_or_default()
    }

    pub fn consensus(&self) -> &[u8] {
        self.part(&self.consensus)
    }

    pub fn certs(&self) -> &[u8] {
        self.part(&self.certs)
    }

    pub fn microdescs(&self) -> &[u8] {
        self.part(&self.microdescs)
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
        archive,
        consensus,
        certs,
        microdescs,
        summary: Summary {
            valid_after_s: lifetime.valid_after_s,
            fresh_until_s: lifetime.fresh_until_s,
            valid_until_s: lifetime.valid_until_s,
            archive_len,
        },
    })
}
