use alloc::vec::Vec;

use super::boot::{Verdict, judge, parse_mds};
use super::netdir::NetDir;
use super::onion::hsdir_ring;
use crate::channel::Skew;
use crate::kind::Kind;
use crate::path::select::Directory;

pub struct VerifiedDirectory {
    net: NetDir,
}

impl VerifiedDirectory {
    pub fn verify(
        authorities: &[[u8; 20]],
        consensus: &str,
        certs: &str,
        microdescs: &str,
        now_s: u64,
    ) -> Result<Self, Kind> {
        let mut net = match judge(consensus, certs, authorities, now_s, Skew::None, false) {
            Verdict::Accepted(net) => net,
            Verdict::NeedCerts(_) => return Err(Kind::TorDirectoryError),
            Verdict::Rejected(kind) => return Err(kind),
        };
        net.add_microdescs(&parse_mds(microdescs, None));
        Ok(Self { net })
    }

    pub fn refreshed(
        &self,
        authorities: &[[u8; 20]],
        consensus: &str,
        certs: &str,
        now_s: u64,
    ) -> Result<Self, Kind> {
        let mut net = match judge(consensus, certs, authorities, now_s, Skew::None, false) {
            Verdict::Accepted(net) => net,
            Verdict::NeedCerts(_) => return Err(Kind::TorDirectoryError),
            Verdict::Rejected(kind) => return Err(kind),
        };
        let adoptable = net.adoptable(&self.net);
        net.adopt(&self.net, &adoptable);
        Ok(Self { net })
    }

    pub fn add_microdescs(&mut self, microdescs: &str) -> usize {
        self.net.add_microdescs(&parse_mds(microdescs, None))
    }

    pub fn usable(&self) -> usize {
        self.net.md_count()
    }

    pub fn valid_after_s(&self) -> u64 {
        self.net.valid_after_s()
    }

    pub fn with_directory<R>(&self, f: impl FnOnce(&Directory<'_>) -> R) -> Result<R, Kind> {
        self.net
            .with_directory(f)
            .map_err(|_| Kind::TorDirectoryError)
    }

    pub fn hsdirs(&self, blinded: &[u8; 32]) -> Result<Vec<[u8; 32]>, Kind> {
        hsdir_ring(&self.net, blinded)
    }
}

pub fn process_directory(
    authorities: &[[u8; 20]],
    consensus: &str,
    certs: &str,
    microdescs: &str,
    now_s: u64,
) -> Result<usize, Kind> {
    let verified = VerifiedDirectory::verify(authorities, consensus, certs, microdescs, now_s)?;
    verified.with_directory(|_| ())?;
    Ok(verified.usable())
}
