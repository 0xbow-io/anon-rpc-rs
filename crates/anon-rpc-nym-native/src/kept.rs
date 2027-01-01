use blake3::hash;

use crate::bounds::{EXIT_AVOIDED_S, EXITS_AVOIDED_MAX};

pub(crate) const KEY: &str = "nym-choices";
const MAGIC: &[u8; 8] = b"nymkept1";
const CHECK_LEN: usize = 16;
const EXIT_LEN: usize = 40;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Avoided {
    exit: [u8; 32],
    since_s: u64,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Kept {
    pub(crate) gateway: Option<[u8; 32]>,
    avoided: Vec<Avoided>,
}

impl Kept {
    pub(crate) fn avoid(&mut self, exit: [u8; 32], now_s: u64) {
        self.avoided.retain(|held| held.exit != exit);
        if self.avoided.len() == EXITS_AVOIDED_MAX {
            self.avoided.remove(0);
        }
        self.avoided.push(Avoided {
            exit,
            since_s: now_s,
        });
    }

    pub(crate) fn avoided(&self, now_s: u64) -> Vec<[u8; 32]> {
        let recent = self.avoided.iter().filter(|held| {
            let age_s = now_s.checked_sub(held.since_s);
            age_s.is_some_and(|age_s| age_s < EXIT_AVOIDED_S)
        });
        recent.map(|held| held.exit).collect()
    }

    pub(crate) fn encode(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        out.extend_from_slice(&self.gateway.unwrap_or_default());
        for held in &self.avoided {
            out.extend_from_slice(&held.exit);
            out.extend_from_slice(&held.since_s.to_le_bytes());
        }
        let check = hash(&out);
        out.extend_from_slice(check.first_chunk::<CHECK_LEN>().unwrap_or(&[0; CHECK_LEN]));
        out
    }

    pub(crate) fn decode(bytes: &[u8]) -> Option<Kept> {
        let (body, check) = bytes.split_last_chunk::<CHECK_LEN>()?;
        if hash(body).first_chunk::<CHECK_LEN>()? != check {
            return None;
        }
        let body = body.strip_prefix(MAGIC)?;
        let (gateway, exits) = body.split_first_chunk::<32>()?;
        let (exits, rest) = exits.as_chunks::<EXIT_LEN>();
        if !rest.is_empty() || exits.len() > EXITS_AVOIDED_MAX {
            return None;
        }
        let avoided = exits.iter().filter_map(|record| {
            let (exit, since) = record.split_first_chunk::<32>()?;
            Some(Avoided {
                exit: *exit,
                since_s: u64::from_le_bytes(since.try_into().ok()?),
            })
        });
        Some(Kept {
            gateway: (*gateway != [0; 32]).then_some(*gateway),
            avoided: avoided.collect(),
        })
    }
}
