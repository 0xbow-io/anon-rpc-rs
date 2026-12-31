#![no_std]
#![deny(unsafe_code)]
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

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use aead_ciphers::ct;
#[cfg(feature = "alloc")]
use aead_ciphers::vector::{open_buffer, seal_buffer, sealed_vec};
pub use aead_ciphers::{Error, TAG_BYTES};
use aes_gcm::block::{AES256_KEY_LEN, Aes256Enc, BLOCK_LEN};
use aes_gcm::polyval::Polyval;
use ct_wipe::Wipe;

pub const KEY_BYTES: usize = AES256_KEY_LEN;
pub const NONCE_BYTES: usize = 12;
pub const P_MAX: u64 = 1 << 36;
pub const A_MAX: u64 = 1 << 36;

const DERIVED_BLOCKS: usize = 6;
const HALF: usize = BLOCK_LEN / 2;
const AUTH_KEY_BLOCKS: usize = 2;

pub struct Aes256GcmSiv {
    key_generating: Aes256Enc,
    #[cfg(feature = "kat")]
    portable: bool,
}

struct Record {
    auth: Polyval,
    enc: Aes256Enc,
}

impl Aes256GcmSiv {
    pub fn new(key: &[u8; KEY_BYTES]) -> Self {
        Self {
            key_generating: Aes256Enc::new(key),
            #[cfg(feature = "kat")]
            portable: false,
        }
    }

    #[cfg(feature = "kat")]
    #[doc(hidden)]
    pub fn new_portable(key: &[u8; KEY_BYTES]) -> Self {
        Self {
            key_generating: Aes256Enc::portable(key),
            portable: true,
        }
    }

    pub fn is_accelerated(&self) -> bool {
        self.key_generating.is_accelerated()
    }

    pub fn seal_in_place_detached(
        &self,
        nonce: &[u8; NONCE_BYTES],
        aad: &[u8],
        buffer: &mut [u8],
    ) -> Result<[u8; TAG_BYTES], Error> {
        check_lengths(buffer.len(), aad.len())?;
        let record = self.record(nonce);
        let tag = record.tag(nonce, aad, buffer);
        record.ctr(&tag, buffer);
        Ok(tag)
    }

    pub fn open_in_place_detached(
        &self,
        nonce: &[u8; NONCE_BYTES],
        aad: &[u8],
        buffer: &mut [u8],
        tag: &[u8; TAG_BYTES],
    ) -> Result<(), Error> {
        check_lengths(buffer.len(), aad.len())?;
        let record = self.record(nonce);
        record.ctr(tag, buffer);
        let mut expected = record.tag(nonce, aad, buffer);
        let authentic = ct::tags_equal(&expected, tag, TAG_BYTES);
        expected.wipe();
        if !authentic {
            buffer.wipe();
            return Err(Error::Unauthentic);
        }
        Ok(())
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

    #[expect(
        clippy::indexing_slicing,
        reason = "`i` stays below `DERIVED_BLOCKS`, and each half is `HALF` octets of the \
                  `DERIVED_BLOCKS` blocks"
    )]
    fn record(&self, nonce: &[u8; NONCE_BYTES]) -> Record {
        let mut initial = [0u8; BLOCK_LEN];
        initial[4..].copy_from_slice(nonce);
        let mut blocks = [0u8; DERIVED_BLOCKS * BLOCK_LEN];
        self.key_generating.siv_ctr(&initial, &mut blocks);
        let mut auth = [0u8; BLOCK_LEN];
        let mut enc = [0u8; KEY_BYTES];
        let mut i = 0;
        // Bound: `DERIVED_BLOCKS` blocks.
        while i < DERIVED_BLOCKS {
            let half = &blocks[BLOCK_LEN * i..BLOCK_LEN * i + HALF];
            if i < AUTH_KEY_BLOCKS {
                auth[HALF * i..HALF * (i + 1)].copy_from_slice(half);
            } else {
                let at = HALF * (i - AUTH_KEY_BLOCKS);
                enc[at..at + HALF].copy_from_slice(half);
            }
            i += 1;
        }
        #[cfg(feature = "kat")]
        let record = if self.portable {
            Record::portable(&auth, &enc)
        } else {
            Record::new(&auth, &enc)
        };
        #[cfg(not(feature = "kat"))]
        let record = Record::new(&auth, &enc);
        blocks.wipe();
        auth.wipe();
        enc.wipe();
        record
    }
}

impl Record {
    fn new(auth: &[u8; BLOCK_LEN], enc: &[u8; KEY_BYTES]) -> Self {
        Self {
            auth: Polyval::new(auth),
            enc: Aes256Enc::new(enc),
        }
    }

    #[cfg(feature = "kat")]
    fn portable(auth: &[u8; BLOCK_LEN], enc: &[u8; KEY_BYTES]) -> Self {
        Self {
            auth: Polyval::portable(auth),
            enc: Aes256Enc::portable(enc),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`i` stays below `NONCE_BYTES`, shorter than a block"
    )]
    fn tag(&self, nonce: &[u8; NONCE_BYTES], aad: &[u8], text: &[u8]) -> [u8; TAG_BYTES] {
        let mut lengths = [0u8; BLOCK_LEN];
        lengths[..HALF].copy_from_slice(&(8 * aad.len() as u64).to_le_bytes());
        lengths[HALF..].copy_from_slice(&(8 * text.len() as u64).to_le_bytes());
        let mut s = self.auth.hash_segments(aad, text, &lengths);
        let mut i = 0;
        // Bound: `NONCE_BYTES` octets.
        while i < NONCE_BYTES {
            s[i] ^= nonce[i];
            i += 1;
        }
        s[BLOCK_LEN - 1] &= 0x7f;
        self.enc.encrypt(&mut s);
        s
    }

    fn ctr(&self, tag: &[u8; TAG_BYTES], buffer: &mut [u8]) {
        let mut initial = *tag;
        initial[BLOCK_LEN - 1] |= 0x80;
        self.enc.siv_ctr(&initial, buffer);
        initial.wipe();
    }
}

fn check_lengths(text: usize, aad: usize) -> Result<(), Error> {
    if text as u64 > P_MAX {
        return Err(Error::TooLong);
    }
    if aad as u64 > A_MAX {
        return Err(Error::AadTooLong);
    }
    Ok(())
}
