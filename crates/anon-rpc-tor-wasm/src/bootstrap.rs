use alloc::vec::Vec;
use core::ops::Range;

use anon_rpc_tor::dir::{
    self, Consensus, MD_DIGEST_LEN, ParseError, VerifiedAuthCert, VerifyError, authcerts,
    microdesc_digest, microdescs,
};

use crate::zip::{self, ZipError};

pub const ARCHIVE_PACKED_LEN_MAX: usize = 32 << 20;
pub const ARCHIVE_LEN_MAX: u32 = 64 << 20;
pub const CERTS_MAX: usize = 64;
pub const CONSENSUS_NAME: &str = "bootstrap/consensus-microdesc.txt";
pub const CERTS_NAME: &str = "bootstrap/authority-certs.txt";
pub const MICRODESCS_NAME: &str = "bootstrap/microdescs.txt";

const _: () = assert!(ARCHIVE_PACKED_LEN_MAX <= ARCHIVE_LEN_MAX as usize);
const _: () = assert!(dir::CONSENSUS_LEN_MAX <= ARCHIVE_LEN_MAX as usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootstrapError {
    PackedTooLarge,
    ArchiveTooLarge,
    Zstd,
    Zip(ZipError),
    Missing(&'static str),
    Utf8(&'static str),
    TooManyCerts,
    Cert(ParseError),
    NoTrustedCert,
    Consensus(ParseError),
    Verify(VerifyError),
    TooManyRelays,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Summary {
    pub certs: u8,
    pub relays: u32,
    pub microdescs: u32,
    pub valid_after_s: i64,
    pub fresh_until_s: i64,
    pub valid_until_s: i64,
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

fn text<'a>(entries: &[zip::Entry<'a>], name: &'static str) -> Result<(&'a str, Range<usize>), BootstrapError> {
    let entry = zip::find(entries, name).ok_or(BootstrapError::Missing(name))?;
    let text = core::str::from_utf8(entry.data).map_err(|_| BootstrapError::Utf8(name))?;
    Ok((text, entry.data_at..entry.data_at + entry.data.len()))
}

pub fn verify_archive(archive: Vec<u8>, now_s: u64) -> Result<Directory, BootstrapError> {
    Ok(check_consensus(archive, now_s)?.match_microdescs())
}

#[derive(Debug)]
pub struct Checked {
    archive: Vec<u8>,
    consensus: Range<usize>,
    certs: Range<usize>,
    microdescs: Range<usize>,
    wanted: Vec<[u8; MD_DIGEST_LEN]>,
    summary: Summary,
}

pub fn check_consensus(archive: Vec<u8>, now_s: u64) -> Result<Checked, BootstrapError> {
    if archive.len() > ARCHIVE_LEN_MAX as usize {
        return Err(BootstrapError::ArchiveTooLarge);
    }
    let entries = zip::entries(&archive).map_err(BootstrapError::Zip)?;
    let (consensus_text, consensus) = text(&entries, CONSENSUS_NAME)?;
    let (certs_text, certs) = text(&entries, CERTS_NAME)?;
    let (_, microdescs) = text(&entries, MICRODESCS_NAME)?;
    let (summary, wanted) = verify_consensus(consensus_text, certs_text, now_s)?;
    drop(entries);
    Ok(Checked {
        archive,
        consensus,
        certs,
        microdescs,
        wanted,
        summary,
    })
}

fn trusted_certs(text: &str, now_s: u64) -> Result<Vec<VerifiedAuthCert<'_>>, BootstrapError> {
    let mut verified = Vec::new();
    for (index, document) in authcerts(text).enumerate() {
        if index >= CERTS_MAX {
            return Err(BootstrapError::TooManyCerts);
        }
        let cert = document.parsed.map_err(BootstrapError::Cert)?;
        if let Ok(cert) = cert.verify(now_s) {
            verified.push(cert);
        }
    }
    if verified.is_empty() {
        return Err(BootstrapError::NoTrustedCert);
    }
    Ok(verified)
}

fn verify_consensus(
    consensus_text: &str,
    certs_text: &str,
    now_s: u64,
) -> Result<(Summary, Vec<[u8; MD_DIGEST_LEN]>), BootstrapError> {
    let certs = trusted_certs(certs_text, now_s)?;
    let consensus = Consensus::parse(consensus_text).map_err(BootstrapError::Consensus)?;
    if sim_canary!("skip-consensus-signatures") {
        consensus.check_lifetime(now_s)
    } else {
        consensus.verify(&certs, now_s)
    }
    .map_err(BootstrapError::Verify)?;
    let relays = u32::try_from(consensus.relays.len()).map_err(|_| BootstrapError::TooManyRelays)?;
    let mut wanted: Vec<[u8; MD_DIGEST_LEN]> = Vec::new();
    for relay in &consensus.relays {
        wanted.push(relay.md_digest);
    }
    wanted.sort_unstable();
    wanted.dedup();
    let summary = Summary {
        certs: u8::try_from(certs.len()).map_err(|_| BootstrapError::TooManyCerts)?,
        relays,
        microdescs: 0,
        valid_after_s: consensus.valid_after_s,
        fresh_until_s: consensus.fresh_until_s,
        valid_until_s: consensus.valid_until_s,
    };
    Ok((summary, wanted))
}

impl Checked {
    pub fn summary(&self) -> Summary {
        self.summary
    }

    pub fn match_microdescs(self) -> Directory {
        let text = self
            .archive
            .get(self.microdescs.clone())
            .and_then(|bytes| core::str::from_utf8(bytes).ok())
            .unwrap_or_default();
        let mut found = Vec::new();
        found.resize(self.wanted.len(), false);
        let mut matched: u32 = 0;
        for document in microdescs(text) {
            let digest = microdesc_digest(document.text);
            let listed = self.wanted.binary_search(&digest);
            let listed = if sim_canary!("skip-microdesc-digest") {
                listed.or(Ok(0))
            } else {
                listed
            };
            let Ok(at) = listed else {
                continue;
            };
            let Some(seen) = found.get_mut(at) else {
                continue;
            };
            if (*seen && !sim_canary!("skip-microdesc-digest")) || document.parsed.is_err() {
                continue;
            }
            *seen = true;
            matched += 1;
        }
        assert!(
            matched as usize <= self.wanted.len(),
            "each listed digest matches once"
        );
        Directory {
            archive: self.archive,
            consensus: self.consensus,
            certs: self.certs,
            microdescs: self.microdescs,
            summary: Summary {
                microdescs: matched,
                ..self.summary
            },
        }
    }
}
