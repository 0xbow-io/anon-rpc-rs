#![forbid(unsafe_code)]

use core::fmt;

use ct_choice::CtEq;
use ct_wipe::Wipe;

use crate::chunk::ChunkState;
use crate::hasher::Hasher;
use crate::oneshot::{hash, single_chunk};
use crate::portable::{BLOCK_LEN, CHUNK_LEN, IV, OUT_LEN};
use crate::wipe;

const IPAD: u8 = 0x36;
const OPAD: u8 = 0x5c;

pub const HKDF_OUTPUT_BYTES_MAX: usize = 255 * OUT_LEN;

pub const HKDF_INFO_PARTS_MAX: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacError;

impl fmt::Display for MacError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the authentication tag doesn't match")
    }
}

impl core::error::Error for MacError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HkdfError {
    OutputTooLong,
    TooManyInfoParts,
}

impl fmt::Display for HkdfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::OutputTooLong => "HKDF-BLAKE3 writes at most 8160 bytes",
            Self::TooManyInfoParts => "HKDF-BLAKE3 takes at most 8 info parts",
        })
    }
}

impl core::error::Error for HkdfError {}

const CHUNK_DATA_BYTES_MAX: usize = CHUNK_LEN - BLOCK_LEN;

#[expect(
    clippy::indexing_slicing,
    reason = "a key of at most 64 bytes fits the 64-byte block"
)]
fn padded_key(key: &[u8]) -> [u8; BLOCK_LEN] {
    let mut block = [0u8; BLOCK_LEN];
    if key.len() > BLOCK_LEN {
        block[..OUT_LEN].copy_from_slice(&hash(key));
    } else {
        block[..key.len()].copy_from_slice(key);
    }
    block
}

#[derive(Clone)]
struct ChunkMac {
    inner: ChunkState,
    outer_block: [u8; BLOCK_LEN],
}

impl ChunkMac {
    fn new(key: &[u8]) -> Self {
        let mut block = padded_key(key);
        xor_pad(&mut block, IPAD);
        let mut inner = ChunkState::new(&IV, 0, 0);
        inner.update(&block);
        xor_pad(&mut block, IPAD ^ OPAD);
        let mac = Self {
            inner,
            outer_block: block,
        };
        block.wipe();
        mac
    }

    #[inline(never)]
    fn tag_unwiped(&mut self, parts: &[&[u8]]) -> [u8; OUT_LEN] {
        for part in parts {
            self.inner.update(part);
        }
        outer(&self.outer_block, &self.inner.output().root_hash())
    }
}

impl Drop for ChunkMac {
    fn drop(&mut self) {
        self.inner.wipe();
        self.outer_block.wipe();
    }
}

fn xor_pad(block: &mut [u8; BLOCK_LEN], pad: u8) {
    for byte in block.iter_mut() {
        *byte ^= pad;
    }
}

#[derive(Clone)]
pub struct Hmac {
    inner: Hasher,
    outer_block: [u8; BLOCK_LEN],
}

impl fmt::Debug for Hmac {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Hmac").finish_non_exhaustive()
    }
}

impl Hmac {
    pub fn new(key: &[u8]) -> Self {
        let mac = Self::new_unwiped(key);
        wipe::frames::<{ wipe::TREE_FRAMES }>();
        mac
    }

    #[inline(never)]
    fn new_unwiped(key: &[u8]) -> Self {
        let mut block = padded_key(key);
        xor_pad(&mut block, IPAD);
        let mut inner = Hasher::new();
        inner.absorb(&block);
        xor_pad(&mut block, IPAD ^ OPAD);
        Self {
            inner,
            outer_block: block,
        }
    }

    pub fn update(&mut self, data: &[u8]) -> &mut Self {
        self.inner.update(data);
        self
    }

    pub fn finalize(&self) -> [u8; OUT_LEN] {
        let tag = self.tag();
        wipe::frames::<{ wipe::MERGE_FRAMES }>();
        tag
    }

    #[inline(never)]
    fn tag(&self) -> [u8; OUT_LEN] {
        outer(&self.outer_block, &self.inner.root_unwiped())
    }

    pub fn verify(&self, tag: &[u8]) -> Result<(), MacError> {
        let mut expected = self.finalize();
        let equal = tag.len() == OUT_LEN && bool::from(expected.as_slice().ct_eq(tag));
        expected.wipe();
        if equal { Ok(()) } else { Err(MacError) }
    }
}

impl Drop for Hmac {
    fn drop(&mut self) {
        self.outer_block.wipe();
    }
}

fn outer(outer_block: &[u8; BLOCK_LEN], inner: &[u8; OUT_LEN]) -> [u8; OUT_LEN] {
    let mut message = [0u8; BLOCK_LEN + OUT_LEN];
    let (block, digest) = message.split_at_mut(BLOCK_LEN);
    block.copy_from_slice(outer_block);
    digest.copy_from_slice(inner);
    single_chunk(&message, &IV, 0).root_hash()
}

pub fn hmac(key: &[u8], data: &[u8]) -> [u8; OUT_LEN] {
    if data.len() <= CHUNK_DATA_BYTES_MAX {
        let tag = short_hmac(key, data);
        wipe::frames::<{ wipe::MERGE_FRAMES }>();
        tag
    } else {
        let tag = long_hmac(key, data);
        wipe::frames::<{ wipe::HASHER_FRAMES }>();
        tag
    }
}

#[inline(never)]
fn short_hmac(key: &[u8], data: &[u8]) -> [u8; OUT_LEN] {
    ChunkMac::new(key).tag_unwiped(&[data])
}

#[inline(never)]
fn long_hmac(key: &[u8], data: &[u8]) -> [u8; OUT_LEN] {
    let mut block = padded_key(key);
    xor_pad(&mut block, IPAD);
    let mut hasher = Hasher::new();
    hasher.absorb(&block);
    hasher.absorb(data);
    xor_pad(&mut block, IPAD ^ OPAD);
    outer(&block, &hasher.root_unwiped())
}

pub fn hmac_verify(key: &[u8], data: &[u8], tag: &[u8]) -> Result<(), MacError> {
    let mut expected = hmac(key, data);
    let equal = tag.len() == OUT_LEN && bool::from(expected.as_slice().ct_eq(tag));
    expected.wipe();
    if equal { Ok(()) } else { Err(MacError) }
}

#[derive(Clone)]
pub struct Prk([u8; OUT_LEN]);

impl fmt::Debug for Prk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Prk").finish_non_exhaustive()
    }
}

impl Drop for Prk {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

impl Prk {
    pub fn from_bytes(bytes: &[u8; OUT_LEN]) -> Self {
        Self(*bytes)
    }

    pub fn as_bytes(&self) -> &[u8; OUT_LEN] {
        &self.0
    }

    pub fn expand(&self, info: &[u8], okm: &mut [u8]) -> Result<(), HkdfError> {
        self.expand_parts(&[info], okm)
    }

    pub fn expand_parts(&self, info: &[&[u8]], okm: &mut [u8]) -> Result<(), HkdfError> {
        if okm.len() > HKDF_OUTPUT_BYTES_MAX {
            return Err(HkdfError::OutputTooLong);
        }
        if info.len() > HKDF_INFO_PARTS_MAX {
            return Err(HkdfError::TooManyInfoParts);
        }
        let info_len = info
            .iter()
            .fold(0usize, |sum, part| sum.saturating_add(part.len()));
        if info_len < CHUNK_DATA_BYTES_MAX - OUT_LEN {
            self.expand_in_chunks(info, okm)?;
            wipe::frames::<{ wipe::MERGE_FRAMES }>();
        } else {
            self.expand_streamed(info, okm)?;
            wipe::frames::<{ wipe::HASHER_FRAMES }>();
        }
        Ok(())
    }

    #[inline(never)]
    fn expand_in_chunks(&self, info: &[&[u8]], okm: &mut [u8]) -> Result<(), HkdfError> {
        let keyed = ChunkMac::new(&self.0);
        let mut previous = [0u8; OUT_LEN];
        let mut previous_len = 0;
        for (index, block) in okm.chunks_mut(OUT_LEN).enumerate() {
            let mut mac = keyed.clone();
            mac.inner
                .update(previous.get(..previous_len).unwrap_or_default());
            for part in info {
                mac.inner.update(part);
            }
            let counter = u8::try_from(index + 1).map_err(|_| HkdfError::OutputTooLong)?;
            previous = mac.tag_unwiped(&[&[counter]]);
            previous_len = OUT_LEN;
            let len = block.len();
            block.copy_from_slice(previous.get(..len).unwrap_or_default());
        }
        Ok(())
    }

    #[inline(never)]
    fn expand_streamed(&self, info: &[&[u8]], okm: &mut [u8]) -> Result<(), HkdfError> {
        let keyed = Hmac::new(&self.0);
        let mut previous = [0u8; OUT_LEN];
        let mut previous_len = 0;
        for (index, block) in okm.chunks_mut(OUT_LEN).enumerate() {
            let mut mac = keyed.clone();
            mac.update(previous.get(..previous_len).unwrap_or_default());
            for part in info {
                mac.update(part);
            }
            let counter = u8::try_from(index + 1).map_err(|_| HkdfError::OutputTooLong)?;
            mac.update(&[counter]);
            previous = mac.finalize();
            previous_len = OUT_LEN;
            let len = block.len();
            block.copy_from_slice(previous.get(..len).unwrap_or_default());
        }
        Ok(())
    }
}

pub fn hkdf_extract(salt: Option<&[u8]>, ikm: &[u8]) -> Prk {
    Prk(hmac(salt.unwrap_or(&[0; OUT_LEN]), ikm))
}

pub fn hkdf(salt: Option<&[u8]>, ikm: &[u8], info: &[u8], okm: &mut [u8]) -> Result<(), HkdfError> {
    hkdf_extract(salt, ikm).expand(info, okm)
}
