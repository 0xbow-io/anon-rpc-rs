use ct_wipe::Wipe;

use crate::ghash::{self, Ghash, Key};

pub const POLYVAL_KEY_LEN: usize = 16;
pub const POLYVAL_BLOCK_LEN: usize = 16;
const GHASH_REDUCTION: u128 = 0xe1 << 120;

pub struct Polyval(Key);

impl Polyval {
    pub fn new(h: &[u8; POLYVAL_KEY_LEN]) -> Self {
        Self::with(h, ghash::Backend::detect())
    }

    #[cfg(feature = "kat")]
    #[doc(hidden)]
    pub fn portable(h: &[u8; POLYVAL_KEY_LEN]) -> Self {
        Self::with(h, ghash::Backend::Portable)
    }

    fn with(h: &[u8; POLYVAL_KEY_LEN], backend: ghash::Backend) -> Self {
        let mut reversed = u128::from_le_bytes(*h);
        let carry = 0u128.wrapping_sub(reversed & 1);
        let mut key = ((reversed >> 1) ^ (carry & GHASH_REDUCTION)).to_be_bytes();
        let polyval = Self(Key::new(&key, backend));
        reversed.wipe();
        key.wipe();
        polyval
    }

    pub fn hash<const BLOCKS: usize>(
        &self,
        blocks: &[[u8; POLYVAL_BLOCK_LEN]; BLOCKS],
    ) -> [u8; POLYVAL_BLOCK_LEN] {
        const { assert!(BLOCKS > 0, "POLYVAL hashes at least one block") };
        let mut reversed = *blocks;
        for block in &mut reversed {
            block.reverse();
        }
        let (head, last) = reversed.split_at(BLOCKS - 1);
        let mut digest = match last.first() {
            Some(last) => self.0.hash(head.as_flattened(), &[], last),
            None => [0; POLYVAL_BLOCK_LEN],
        };
        reversed.wipe();
        digest.reverse();
        digest
    }

    pub fn hash_one(&self, block: &[u8; POLYVAL_BLOCK_LEN]) -> [u8; POLYVAL_BLOCK_LEN] {
        let mut ghash = Ghash::new(&self.0);
        let mut reversed = *block;
        reversed.reverse();
        ghash.block(&reversed);
        reversed.wipe();
        let mut digest = ghash.finish();
        digest.reverse();
        digest
    }
}
