use alloc::collections::VecDeque;

use ct_wipe::Wipe;

use crate::address::Recipient;
use crate::crypt::{KEY_LEN, STREAM_KEY_LEN};
use crate::packet::{Rotation, Timing};
use crate::rng::Drbg;
use crate::sphinx::{self, ADDRESS_LEN, HEADER_LEN, HOPS, Route};
use crate::wire::Writer;

pub const BLOCK_LEN: usize = STREAM_KEY_LEN + HEADER_LEN + ADDRESS_LEN + HOPS * sphinx::SEED_LEN;
pub const BLOCKS_HEADER_LEN: usize = 4;
pub const KEYS_MAX: usize = 1024;

const _: () = assert!(BLOCK_LEN == 460);

pub struct ReplyKey {
    digest: [u8; KEY_LEN],
    key: [u8; STREAM_KEY_LEN],
    rotation: u32,
}

impl ReplyKey {
    pub fn key(&self) -> &[u8; STREAM_KEY_LEN] {
        &self.key
    }
}

impl Drop for ReplyKey {
    fn drop(&mut self) {
        self.key.wipe();
    }
}

#[derive(Default)]
pub struct ReplyKeys {
    keys: VecDeque<ReplyKey>,
    overtaken: usize,
}

impl ReplyKeys {
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    pub fn unspent(&self) -> usize {
        self.keys.len() - self.overtaken
    }

    fn insert(&mut self, key: ReplyKey) {
        if self.keys.len() == KEYS_MAX {
            self.keys.pop_front();
            self.overtaken = self.overtaken.saturating_sub(1);
        }
        self.keys.push_back(key);
    }

    pub fn take(&mut self, digest: &[u8; KEY_LEN]) -> Option<ReplyKey> {
        let index = self.keys.iter().position(|key| key.digest == *digest)?;
        self.overtaken = if index < self.overtaken {
            self.overtaken - 1
        } else {
            index
        };
        self.keys.remove(index)
    }

    pub fn forget_before(&mut self, rotation: u32) {
        let before = self.keys.len();
        self.keys.retain(|key| key.rotation >= rotation);
        let gone = before - self.keys.len();
        self.overtaken = self.overtaken.saturating_sub(gone);
    }

    pub fn overtake_all(&mut self) {
        self.overtaken = self.keys.len();
    }

    pub fn clear(&mut self) {
        self.keys.clear();
        self.overtaken = 0;
    }
}

pub fn put_blocks_header(writer: &mut Writer<'_>, count: u16, rotation: Rotation) {
    writer.put(&count.to_be_bytes());
    let hops = if count == 0 { 0 } else { HOPS_BYTE };
    writer.put(&[hops, if count == 0 { 0 } else { rotation.byte() }]);
}

const HOPS_BYTE: u8 = 4;
const _: () = assert!(HOPS_BYTE as usize == HOPS);

pub fn put_block(
    rng: &mut Drbg,
    timing: &Timing,
    route: &Route,
    owner: &Recipient,
    rotation: u32,
    keys: &mut ReplyKeys,
    writer: &mut Writer<'_>,
) {
    let key = rng.array::<STREAM_KEY_LEN>();
    let delays = timing.delays(rng);
    let mut header = [0u8; HEADER_LEN];
    let seeds = sphinx::header(rng, route, &delays, &owner.identity, &mut header);
    writer.put(&key);
    writer.put(&header);
    let [first, ..] = route;
    writer.put(&first.address);
    for seed in seeds.as_array() {
        writer.put(seed);
    }
    keys.insert(ReplyKey {
        digest: blake3::hash(&key),
        key,
        rotation,
    });
}
