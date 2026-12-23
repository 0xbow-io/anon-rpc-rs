#[cfg(target_arch = "aarch64")]
mod pmull;

use ct_wipe::Wipe;

use crate::ghash::{self, Ghash, Key};

pub const POLYVAL_KEY_LEN: usize = 16;
pub const POLYVAL_BLOCK_LEN: usize = 16;
const GHASH_REDUCTION: u128 = 0xe1 << 120;

pub type Polyval = Uhf<8>;
pub type PolyvalBlock = Uhf<2>;

pub struct Uhf<const N: usize>(Form<N>);

enum Form<const N: usize> {
    #[cfg(target_arch = "aarch64")]
    Pmull(pmull::Powers<N>),
    Ghash {
        key: [u8; POLYVAL_KEY_LEN],
        backend: ghash::Backend,
    },
}

impl<const N: usize> Drop for Form<N> {
    fn drop(&mut self) {
        match self {
            Self::Ghash { key, .. } => key.wipe(),
            #[cfg(target_arch = "aarch64")]
            Self::Pmull(_) => {}
        }
    }
}

impl<const N: usize> Uhf<N> {
    pub fn new(h: &[u8; POLYVAL_KEY_LEN]) -> Self {
        #[cfg(target_arch = "aarch64")]
        if pmull::available() {
            return Self(Form::Pmull(pmull::powers(h)));
        }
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
        let key = ((reversed >> 1) ^ (carry & GHASH_REDUCTION)).to_be_bytes();
        reversed.wipe();
        Self(Form::Ghash { key, backend })
    }

    pub fn hash<const BLOCKS: usize>(
        &self,
        blocks: &[[u8; POLYVAL_BLOCK_LEN]; BLOCKS],
    ) -> [u8; POLYVAL_BLOCK_LEN] {
        const { assert!(BLOCKS > 0, "POLYVAL hashes at least one block") };
        match &self.0 {
            #[cfg(target_arch = "aarch64")]
            Form::Pmull(powers) => pmull::hash(powers, blocks.as_flattened()),
            Form::Ghash { key, backend } => ghash_blocks(&Key::new(key, *backend), blocks),
        }
    }

    pub fn hash_one(&self, block: &[u8; POLYVAL_BLOCK_LEN]) -> [u8; POLYVAL_BLOCK_LEN] {
        self.hash(core::array::from_ref(block))
    }
}

fn ghash_blocks(key: &Key, blocks: &[[u8; POLYVAL_BLOCK_LEN]]) -> [u8; POLYVAL_BLOCK_LEN] {
    let mut ghash = Ghash::new(key);
    // Bound: one turn per block of the caller's array.
    for block in blocks {
        let mut reversed = *block;
        reversed.reverse();
        ghash.block(&reversed);
        reversed.wipe();
    }
    let mut digest = ghash.finish();
    digest.reverse();
    digest
}
