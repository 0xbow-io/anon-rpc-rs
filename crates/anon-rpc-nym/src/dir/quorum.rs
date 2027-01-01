use alloc::string::String;
use alloc::vec::Vec;

use super::abci::push_decimal;
use super::config::{Contract, Network, QUORUM, SIGNERS};
use super::error::DirError;
use super::hash::blake3_32;
use super::snapshot::{Snapshot, parse_signed, signing_payload};

pub const VOTES_MAX: usize = 4 * SIGNERS;

#[derive(Clone, Debug)]
pub struct Vote {
    pub signer: u8,
    pub digest: [u8; 32],
    pub snapshot: Snapshot,
}

#[derive(Default)]
pub struct Tally {
    votes: Vec<Vote>,
    answered: u8,
    asked_heights: bool,
}

pub fn snapshot_url(
    network: &Network,
    contract: &Contract,
    signer: usize,
    height: Option<u64>,
) -> String {
    let base = network.signers.get(signer).map_or("", |s| s.api_base);
    let mut url = String::from(base);
    url.push_str(if contract.address == network.performance.address {
        "/v1/performance/snapshot/"
    } else {
        "/v1/directory/snapshot/"
    });
    match height {
        Some(height) => push_decimal(&mut url, height),
        None => url.push_str("latest"),
    }
    url
}

impl Tally {
    pub fn record(
        &mut self,
        network: &Network,
        contract: &Contract,
        served_by: usize,
        body: Option<&[u8]>,
    ) {
        let Some(body) = body else {
            return;
        };
        self.answered |= 1u8
            .checked_shl(u32::try_from(served_by).unwrap_or(8))
            .unwrap_or(0);
        let Ok(signed) = parse_signed(body, network, contract) else {
            return;
        };
        let Some(pinned) = network.signers.iter().position(|s| s.key == signed.signer) else {
            return;
        };
        let payload = signing_payload(&signed.snapshot, network, contract);
        if ed25519::verify_strict(&signed.signer, &payload, &signed.signature).is_err()
            && !dir_canary!("dir-skip-snapshot-signature")
        {
            return;
        }
        let voter = u8::try_from(pinned).unwrap_or(u8::MAX);
        let duplicate = self
            .votes
            .iter()
            .any(|v| v.signer == voter && v.snapshot.height == signed.snapshot.height);
        if duplicate || self.votes.len() == VOTES_MAX {
            return;
        }
        self.votes.push(Vote {
            signer: voter,
            digest: blake3_32(&payload),
            snapshot: signed.snapshot,
        });
    }

    pub fn quorum(&self) -> Option<&Vote> {
        let mut best: Option<&Vote> = None;
        for vote in &self.votes {
            let agreeing = self
                .votes
                .iter()
                .filter(|v| v.digest == vote.digest)
                .count();
            let newer = best.is_none_or(|b| vote.snapshot.height > b.snapshot.height);
            let quorum = if dir_canary!("dir-quorum-of-one") {
                1
            } else {
                QUORUM
            };
            if agreeing >= quorum && newer {
                best = Some(vote);
            }
        }
        best
    }

    pub fn signers_of(&self, digest: &[u8; 32]) -> Vec<u8> {
        self.votes
            .iter()
            .filter(|v| v.digest == *digest)
            .map(|v| v.signer)
            .collect()
    }

    pub fn follow_ups(&mut self) -> Vec<(usize, u64)> {
        if self.asked_heights || self.quorum().is_some() {
            return Vec::new();
        }
        self.asked_heights = true;
        let mut asks = Vec::new();
        for vote in &self.votes {
            for signer in 0..SIGNERS {
                let has = self.votes.iter().any(|v| {
                    usize::from(v.signer) == signer && v.snapshot.height == vote.snapshot.height
                });
                let asked = asks.contains(&(signer, vote.snapshot.height));
                if !has && !asked {
                    asks.push((signer, vote.snapshot.height));
                }
            }
        }
        asks
    }

    pub fn verdict(&self) -> Result<&Vote, DirError> {
        if let Some(vote) = self.quorum() {
            return Ok(vote);
        }
        if self.answered.count_ones() < u32::try_from(QUORUM).unwrap_or(2) {
            return Err(DirError::SignersSilent);
        }
        let disagree = self.votes.iter().any(|a| {
            self.votes
                .iter()
                .any(|b| a.snapshot.height == b.snapshot.height && a.digest != b.digest)
        });
        Err(if disagree {
            DirError::SignersDisagree
        } else {
            DirError::NoQuorum
        })
    }
}
