#![no_std]
#![forbid(unsafe_code)]
#![deny(
    clippy::expect_used,
    clippy::get_unwrap,
    clippy::indexing_slicing,
    clippy::multiple_unsafe_ops_per_block,
    clippy::panic,
    clippy::todo,
    clippy::undocumented_unsafe_blocks,
    clippy::unimplemented,
    clippy::unreachable,
    clippy::unwrap_used
)]

use core::fmt;

use sha2_hmac::{HashFunction, Hmac, hmac};

use crate::wipe::{wipe_bytes, wipe_frames};

mod wipe;

const MAX_OUTPUT_LEN: usize = sha2_hmac::SHA512_LEN;

pub const HKDF_MAX_BLOCKS: usize = 255;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HkdfError {
    OutputTooLong,
    PrkTooShort,
}

impl fmt::Display for HkdfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::OutputTooLong => "HKDF output longer than 255 hash outputs",
            Self::PrkTooShort => "HKDF pseudorandom key shorter than one hash output",
        })
    }
}

impl core::error::Error for HkdfError {}

#[derive(Clone)]
pub struct Hkdf<H: HashFunction> {
    prk: Hmac<H>,
}

impl<H: HashFunction> Hkdf<H> {
    #[inline]
    pub fn new(salt: Option<&[u8]>, ikm: &[u8]) -> Self {
        let mut prk = pseudorandom_key::<H>(salt, ikm);
        let hkdf = Self {
            prk: Hmac::new(prk.as_ref()),
        };
        wipe_bytes(prk.as_mut());
        hkdf
    }

    #[inline]
    pub fn extract(salt: Option<&[u8]>, ikm: &[u8]) -> (H::Digest, Self) {
        let prk = pseudorandom_key::<H>(salt, ikm);
        let hkdf = Self {
            prk: Hmac::new(prk.as_ref()),
        };
        (prk, hkdf)
    }

    pub fn from_prk(prk: &[u8]) -> Result<Self, HkdfError> {
        if prk.len() < H::OUTPUT_LEN {
            return Err(HkdfError::PrkTooShort);
        }
        Ok(Self {
            prk: Hmac::new(prk),
        })
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`HkdfP.expand_spec` proves every range in bounds"
    )]
    #[inline]
    pub fn expand(&self, info: &[u8], okm: &mut [u8]) -> Result<(), HkdfError> {
        if okm.len() > HKDF_MAX_BLOCKS * H::OUTPUT_LEN {
            return Err(HkdfError::OutputTooLong);
        }
        let mut previous = H::zero_digest();
        let mut counter: u8 = 0;
        let mut offset = 0;
        while offset < okm.len() {
            assert!(
                usize::from(counter) < HKDF_MAX_BLOCKS,
                "the length check bounds the blocks"
            );
            counter += 1;
            let mut mac = self.prk.clone();
            if counter > 1 {
                mac.update_unwiped(previous.as_ref());
            }
            mac.update_unwiped(info);
            mac.update_unwiped(&[counter]);
            let mut block = mac.finalize_unwiped();
            let take = min(H::OUTPUT_LEN, okm.len() - offset);
            okm[offset..offset + take].copy_from_slice(&block.as_ref()[..take]);
            offset += take;
            previous = block;
            wipe_bytes(block.as_mut());
        }
        wipe_bytes(previous.as_mut());
        wipe_frames();
        Ok(())
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`HkdfP.pseudorandom_key_spec` proves the range in bounds"
)]
#[inline]
fn pseudorandom_key<H: HashFunction>(salt: Option<&[u8]>, ikm: &[u8]) -> H::Digest {
    assert!(
        H::OUTPUT_LEN <= MAX_OUTPUT_LEN,
        "the digest fits the salt buffer"
    );
    let zeros = [0u8; MAX_OUTPUT_LEN];
    let salt = salt_or(salt, &zeros[..H::OUTPUT_LEN]);
    hmac::<H>(salt, ikm)
}

#[inline]
fn salt_or<'a>(salt: Option<&'a [u8]>, zeros: &'a [u8]) -> &'a [u8] {
    match salt {
        Some(salt) => salt,
        None => zeros,
    }
}

#[inline]
const fn min(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}
