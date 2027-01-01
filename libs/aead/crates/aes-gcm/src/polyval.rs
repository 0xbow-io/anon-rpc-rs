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
        self.hash_padded(blocks, &[])
    }

    #[expect(
        clippy::inline_always,
        reason = "the dispatch folds into the caller so its blocks need no copy"
    )]
    #[inline(always)]
    pub fn hash_padded(
        &self,
        lead: &[[u8; POLYVAL_BLOCK_LEN]],
        rest: &[u8],
    ) -> [u8; POLYVAL_BLOCK_LEN] {
        match &self.0 {
            #[cfg(target_arch = "aarch64")]
            Form::Pmull(powers) => pmull::hash(powers, lead, rest),
            Form::Ghash { key, backend } => ghash_padded(&Key::new(key, *backend), lead, rest),
        }
    }

    pub fn hash_segments(
        &self,
        aad: &[u8],
        text: &[u8],
        last: &[u8; POLYVAL_BLOCK_LEN],
    ) -> [u8; POLYVAL_BLOCK_LEN] {
        match &self.0 {
            #[cfg(target_arch = "aarch64")]
            Form::Pmull(powers) => pmull::hash_segments(powers, aad, text, last),
            Form::Ghash { key, backend } => {
                ghash_segments(&Key::new(key, *backend), aad, text, last)
            }
        }
    }

    pub fn hash_one(&self, block: &[u8; POLYVAL_BLOCK_LEN]) -> [u8; POLYVAL_BLOCK_LEN] {
        self.hash(core::array::from_ref(block))
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`i` stays below the length of the blocks it indexes, and `partial` has fewer than \
              16 octets"
)]
fn ghash_padded(
    key: &Key,
    lead: &[[u8; POLYVAL_BLOCK_LEN]],
    rest: &[u8],
) -> [u8; POLYVAL_BLOCK_LEN] {
    let mut hasher = Ghash::new(key);
    let mut i = 0;
    // Bound: one turn per lead block.
    while i < lead.len() {
        hasher.reversed_block(&lead[i]);
        i += 1;
    }
    let (blocks, partial) = rest.as_chunks::<POLYVAL_BLOCK_LEN>();
    let mut i = 0;
    // Bound: one turn per whole block of `rest`.
    while i < blocks.len() {
        hasher.reversed_block(&blocks[i]);
        i += 1;
    }
    if !partial.is_empty() {
        let mut last = [0u8; POLYVAL_BLOCK_LEN];
        last[..partial.len()].copy_from_slice(partial);
        hasher.reversed_block(&last);
        last.wipe();
    }
    let mut digest = hasher.finish();
    digest.reverse();
    digest
}

fn ghash_segments(
    key: &Key,
    aad: &[u8],
    text: &[u8],
    last: &[u8; POLYVAL_BLOCK_LEN],
) -> [u8; POLYVAL_BLOCK_LEN] {
    let mut hasher = Ghash::new(key);
    reversed_padded(&mut hasher, aad);
    reversed_padded(&mut hasher, text);
    hasher.reversed_block(last);
    let mut digest = hasher.finish();
    digest.reverse();
    digest
}

#[expect(
    clippy::indexing_slicing,
    reason = "`i` stays below the number of whole blocks, and `partial` has fewer than 16 octets"
)]
fn reversed_padded(hasher: &mut Ghash<'_>, data: &[u8]) {
    let (blocks, partial) = data.as_chunks::<POLYVAL_BLOCK_LEN>();
    let mut i = 0;
    // Bound: one turn per whole block of `data`.
    while i < blocks.len() {
        hasher.reversed_block(&blocks[i]);
        i += 1;
    }
    if !partial.is_empty() {
        let mut last = [0u8; POLYVAL_BLOCK_LEN];
        last[..partial.len()].copy_from_slice(partial);
        hasher.reversed_block(&last);
        last.wipe();
    }
}
