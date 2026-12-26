#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use ct_wipe::Wipe;

use crate::aes::{self, Aes, Block};
use crate::ghash;
#[cfg(feature = "alloc")]
use crate::vector::{open_buffer, seal_buffer, sealed_vec};
use crate::{Error, TAG_BYTES, ct};

pub const KEY128_BYTES: usize = 16;
pub const KEY256_BYTES: usize = 32;
pub const NONCE_BYTES: usize = 12;
pub const P_MAX: u64 = (1 << 36) - 32;
pub const A_MAX: u64 = (1 << 61) - 1;

const BLOCK_BYTES: usize = 16;
const BATCH: usize = 4;
#[cfg(target_arch = "aarch64")]
const FUSED_MIN_BYTES: usize = 512;

pub(crate) struct Gcm {
    aes: Aes,
    hash: ghash::Key,
}

pub(crate) fn counter_block(icb: &Block, n: u32) -> Block {
    let mut block = *icb;
    let counter = u32::from_be_bytes([icb[12], icb[13], icb[14], icb[15]]).wrapping_add(n);
    block[12..].copy_from_slice(&counter.to_be_bytes());
    block
}

#[expect(
    clippy::indexing_slicing,
    reason = "`GcmXor.xor_into_spec` proves every index in bounds"
)]
fn xor_into(chunk: &mut [u8], keystream: &Block) {
    assert!(chunk.len() <= BLOCK_BYTES, "a chunk is at most one block");
    if let Ok(whole) = <&mut Block>::try_from(&mut *chunk) {
        *whole = (u128::from_ne_bytes(*whole) ^ u128::from_ne_bytes(*keystream)).to_ne_bytes();
        return;
    }
    let mut i = 0;
    // Bound: one octet per iteration, `chunk.len()` iterations.
    while i < chunk.len() {
        chunk[i] ^= keystream[i];
        i += 1;
    }
}

fn lengths(aad: usize, text: usize) -> Block {
    let mut lengths = [0u8; 16];
    lengths[..8].copy_from_slice(&(8 * aad as u64).to_be_bytes());
    lengths[8..].copy_from_slice(&(8 * text as u64).to_be_bytes());
    lengths
}

pub(crate) fn check_lengths(text: usize, aad: usize) -> Result<(), Error> {
    if text as u64 > P_MAX {
        return Err(Error::TooLong);
    }
    if aad as u64 > A_MAX {
        return Err(Error::AadTooLong);
    }
    Ok(())
}

impl Gcm {
    #[inline]
    pub(crate) fn new(key: &[u8], cipher: aes::Backend, hash: ghash::Backend) -> Self {
        let cipher = Aes::new(key, cipher);
        let mut h = [0u8; 16];
        cipher.encrypt1(&mut h);
        let hash = ghash::Key::new(&h, hash);
        h.wipe();
        Self { aes: cipher, hash }
    }

    fn j0_96(nonce: &[u8; NONCE_BYTES]) -> Block {
        let mut j0 = [0u8; 16];
        j0[..NONCE_BYTES].copy_from_slice(nonce);
        j0[15] = 1;
        j0
    }

    #[cfg(feature = "kat")]
    pub(crate) fn j0(&self, iv: &[u8]) -> Block {
        if let Ok(nonce) = <&[u8; NONCE_BYTES]>::try_from(iv) {
            return Self::j0_96(nonce);
        }
        let mut hash = ghash::Ghash::new(&self.hash);
        hash.padded(iv);
        let mut lengths = [0u8; 16];
        lengths[8..].copy_from_slice(&(8 * iv.len() as u64).to_be_bytes());
        hash.block(&lengths);
        hash.finish()
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`GcmCtrLoop.ctr_spec` proves every index in bounds"
    )]
    pub(crate) fn ctr(&self, icb: &Block, buffer: &mut [u8]) {
        let len = buffer.len();
        let mut offset = 0;
        let mut n = 0u32;
        // Bound: four blocks per iteration, at most `ceil(len / 64)` iterations.
        while offset < len {
            let mut blocks = [
                counter_block(icb, n),
                counter_block(icb, n.wrapping_add(1)),
                counter_block(icb, n.wrapping_add(2)),
                counter_block(icb, n.wrapping_add(3)),
            ];
            self.aes.encrypt4(&mut blocks);
            let mut k = 0;
            // Bound: at most `BATCH` blocks.
            while k < BATCH && offset < len {
                let end = if len - offset >= BLOCK_BYTES {
                    offset + BLOCK_BYTES
                } else {
                    len
                };
                xor_into(&mut buffer[offset..end], &blocks[k]);
                offset = end;
                k += 1;
            }
            blocks.wipe();
            n = n.wrapping_add(4);
        }
    }

    fn gctr(&self, j0: &Block, buffer: &mut [u8]) -> Block {
        if let Some(pad) = self.aes.gctr(j0, buffer) {
            return pad;
        }
        self.ctr(&counter_block(j0, 1), buffer);
        let mut pad = *j0;
        self.aes.encrypt1(&mut pad);
        let out = pad;
        pad.wipe();
        out
    }

    fn tag(&self, mut pad: Block, aad: &[u8], ciphertext: &[u8]) -> [u8; TAG_BYTES] {
        let lengths = lengths(aad.len(), ciphertext.len());
        let s = self.hash.hash(aad, ciphertext, &lengths);
        let pad_now = *core::hint::black_box(&pad);
        let tag = (u128::from_ne_bytes(s) ^ u128::from_ne_bytes(pad_now)).to_ne_bytes();
        pad.wipe();
        tag
    }

    #[cfg(target_arch = "aarch64")]
    #[inline]
    fn fused(&self, j0: &Block, aad: &[u8], buffer: &mut [u8], open: bool) -> Option<Block> {
        if buffer.len() >= FUSED_MIN_BYTES
            && let Some(powers) = self.hash.powers()
        {
            let lengths = lengths(aad.len(), buffer.len());
            return self.aes.gcm(powers, j0, aad, buffer, &lengths, open);
        }
        None
    }

    pub(crate) fn seal(
        &self,
        j0: &Block,
        aad: &[u8],
        buffer: &mut [u8],
    ) -> Result<[u8; TAG_BYTES], Error> {
        check_lengths(buffer.len(), aad.len())?;
        #[cfg(target_arch = "aarch64")]
        if let Some(tag) = self.fused(j0, aad, buffer, false) {
            return Ok(tag);
        }
        let pad = self.gctr(j0, buffer);
        Ok(self.tag(pad, aad, buffer))
    }

    pub(crate) fn open(
        &self,
        j0: &Block,
        aad: &[u8],
        buffer: &mut [u8],
        expected: &[u8; TAG_BYTES],
        tag_len: usize,
    ) -> Result<(), Error> {
        check_lengths(buffer.len(), aad.len())?;
        #[cfg(target_arch = "aarch64")]
        if let Some(computed) = self.fused(j0, aad, buffer, true) {
            if !ct::tags_equal(&computed, expected, tag_len) {
                ct::clear(buffer);
                return Err(Error::Unauthentic);
            }
            return Ok(());
        }
        let mut no_text: [u8; 0] = [];
        let pad = self.gctr(j0, &mut no_text);
        let computed = self.tag(pad, aad, buffer);
        if !ct::tags_equal(&computed, expected, tag_len) {
            ct::clear(buffer);
            return Err(Error::Unauthentic);
        }
        self.gctr(j0, buffer);
        Ok(())
    }

    #[cfg(feature = "kat")]
    pub(crate) fn aes(&self) -> &Aes {
        &self.aes
    }
}

macro_rules! aes_gcm {
    ($(#[$doc:meta])* $name:ident, $key_bytes:ident) => {
        $(#[$doc])*
        pub struct $name {
            gcm: Gcm,
        }

        impl $name {
            pub fn new(key: &[u8; $key_bytes]) -> Self {
                Self {
                    gcm: Gcm::new(key, aes::Backend::detect(), ghash::Backend::detect()),
                }
            }

            #[cfg(feature = "kat")]
            #[doc(hidden)]
            pub fn new_portable(key: &[u8; $key_bytes]) -> Self {
                Self {
                    gcm: Gcm::new(key, aes::Backend::Portable, ghash::Backend::Portable),
                }
            }

            pub fn is_accelerated(&self) -> bool {
                self.gcm.aes.backend() != aes::Backend::Portable
            }

            pub fn seal_in_place_detached(
                &self,
                nonce: &[u8; NONCE_BYTES],
                aad: &[u8],
                buffer: &mut [u8],
            ) -> Result<[u8; TAG_BYTES], Error> {
                self.gcm.seal(&Gcm::j0_96(nonce), aad, buffer)
            }

            pub fn open_in_place_detached(
                &self,
                nonce: &[u8; NONCE_BYTES],
                aad: &[u8],
                buffer: &mut [u8],
                tag: &[u8; TAG_BYTES],
            ) -> Result<(), Error> {
                self.gcm.open(&Gcm::j0_96(nonce), aad, buffer, tag, TAG_BYTES)
            }

            #[cfg(feature = "alloc")]
            pub fn seal(
                &self,
                nonce: &[u8; NONCE_BYTES],
                aad: &[u8],
                plaintext: &[u8],
            ) -> Result<Vec<u8>, Error> {
                let mut out = seal_buffer(plaintext);
                let sealed = self.seal_in_place_detached(nonce, aad, &mut out);
                sealed_vec(out, sealed)
            }

            #[cfg(feature = "alloc")]
            pub fn open(
                &self,
                nonce: &[u8; NONCE_BYTES],
                aad: &[u8],
                sealed: &[u8],
            ) -> Result<Vec<u8>, Error> {
                let Some((mut out, tag)) = open_buffer(sealed) else {
                    return Err(Error::Unauthentic);
                };
                self.open_in_place_detached(nonce, aad, &mut out, &tag)?;
                Ok(out)
            }
        }
    };
}

aes_gcm!(Aes128Gcm, KEY128_BYTES);
aes_gcm!(Aes256Gcm, KEY256_BYTES);
