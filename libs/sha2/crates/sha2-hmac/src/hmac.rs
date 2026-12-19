#![forbid(unsafe_code)]

use core::fmt;

use ct_choice::CtEq;

use crate::hash::sealed::Sealed;
use crate::hash::{HashFunction, MAX_BLOCK_LEN};
use crate::wipe::{wipe_bytes, wipe_frames, wipe_mac_frames};

const IPAD: u8 = 0x36;
const OPAD: u8 = 0x5c;

#[derive(Clone)]
pub struct Hmac<H: HashFunction> {
    inner: H,
    outer: KeyedState<H>,
}

#[derive(Clone)]
struct KeyedState<H: HashFunction>(<H as Sealed>::State);

impl<H: HashFunction> Drop for KeyedState<H> {
    fn drop(&mut self) {
        H::wipe_state(&mut self.0);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacError;

impl fmt::Display for MacError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the authentication tag doesn't match")
    }
}

impl core::error::Error for MacError {}

impl<H: HashFunction> Hmac<H> {
    #[inline]
    pub fn new(key: &[u8]) -> Self {
        let mac = Self::new_unwiped(key);
        wipe_frames();
        mac
    }

    #[doc(hidden)]
    #[expect(
        clippy::indexing_slicing,
        reason = "`HmacP.new_spec` proves every range in bounds"
    )]
    #[inline]
    pub fn new_unwiped(key: &[u8]) -> Self {
        assert!(
            H::BLOCK_LEN <= MAX_BLOCK_LEN,
            "the block fits the key buffer"
        );
        let mut k0 = [0u8; MAX_BLOCK_LEN];
        if key.len() > H::BLOCK_LEN {
            let mut hasher = H::new();
            hasher.update_unwiped(key);
            let mut digest = hasher.finalize_unwiped();
            k0[..H::OUTPUT_LEN].copy_from_slice(digest.as_ref());
            wipe_bytes(digest.as_mut());
        } else if key.len() == H::OUTPUT_LEN {
            k0[..H::OUTPUT_LEN].copy_from_slice(key);
        } else {
            k0[..key.len()].copy_from_slice(key);
        }
        let k0 = &mut k0[..H::BLOCK_LEN];
        xor_byte(k0, IPAD);
        if H::keys_in_pairs() {
            let keyed = keyed_pair(k0);
            wipe_bytes(k0);
            return keyed;
        }
        let inner = H::after_first_block(H::first_block(k0));
        xor_byte(k0, IPAD ^ OPAD);
        let outer = KeyedState(H::first_block(k0));
        wipe_bytes(k0);
        Self { inner, outer }
    }

    #[inline]
    pub fn update(&mut self, data: &[u8]) {
        self.update_unwiped(data);
        wipe_frames();
    }

    #[doc(hidden)]
    #[inline]
    pub fn update_unwiped(&mut self, data: &[u8]) {
        self.inner.update_unwiped(data);
    }

    #[inline]
    pub fn finalize(self) -> H::Digest {
        let tag = self.finalize_unwiped();
        wipe_frames();
        tag
    }

    #[doc(hidden)]
    #[inline]
    pub fn finalize_unwiped(mut self) -> H::Digest {
        self.tag()
    }

    #[inline]
    fn tag(&mut self) -> H::Digest {
        let mut tag = H::zero_digest();
        if H::finish_tail(&self.inner, &self.outer.0, tag.as_mut()) {
            let out = tag;
            wipe_bytes(tag.as_mut());
            return out;
        }
        let mut inner_hash = self.inner.finalize_unwiped();
        H::finish_second_block(&self.outer.0, inner_hash.as_ref(), tag.as_mut());
        wipe_bytes(inner_hash.as_mut());
        tag
    }

    #[doc(hidden)]
    #[inline]
    pub fn chain(&self, u: &mut H::Digest, t: &mut H::Digest, count: u32) -> bool {
        H::hmac_chain(&self.inner, &self.outer.0, u.as_mut(), t.as_mut(), count)
    }

    pub fn verify(self, tag: &[u8]) -> Result<(), MacError> {
        if tag.len() != H::OUTPUT_LEN {
            return Err(MacError);
        }
        self.verify_truncated(tag)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`HmacP.verify_truncated_spec` proves the range in bounds"
    )]
    pub fn verify_truncated(self, tag: &[u8]) -> Result<(), MacError> {
        if tag.is_empty() || tag.len() > H::OUTPUT_LEN {
            return Err(MacError);
        }
        let expected = self.finalize();
        if bytes_equal(&expected.as_ref()[..tag.len()], tag) {
            Ok(())
        } else {
            Err(MacError)
        }
    }
}

#[expect(
    clippy::inline_always,
    reason = "`wipe_mac_frames` runs in the frame that called `mac`"
)]
#[inline(always)]
pub fn hmac<H: HashFunction>(key: &[u8], data: &[u8]) -> H::Digest {
    let tag = mac::<H>(key, data);
    wipe_mac_frames();
    tag
}

#[inline(never)]
fn mac<H: HashFunction>(key: &[u8], data: &[u8]) -> H::Digest {
    let mut mac = Hmac::<H>::new_unwiped(key);
    mac.update_unwiped(data);
    mac.tag()
}

#[expect(
    clippy::indexing_slicing,
    reason = "`HmacP.xor_byte_spec` proves every index in bounds"
)]
#[inline]
fn xor_byte(bytes: &mut [u8], byte: u8) {
    let mut i = 0;
    // Bound: one iteration for each byte of the block.
    while i < bytes.len() {
        bytes[i] ^= byte;
        i += 1;
    }
}

#[inline]
fn bytes_equal(a: &[u8], b: &[u8]) -> bool {
    assert_eq!(a.len(), b.len(), "the caller compares equal lengths");
    bool::from(a.ct_eq(b))
}

#[expect(
    clippy::indexing_slicing,
    reason = "`HmacP.keyed_pair_spec` proves the range in bounds"
)]
#[inline]
fn keyed_pair<H: HashFunction>(ipad_block: &[u8]) -> Hmac<H> {
    let mut opad_block = [0u8; MAX_BLOCK_LEN];
    let opad_block = &mut opad_block[..H::BLOCK_LEN];
    opad_block.copy_from_slice(ipad_block);
    xor_byte(opad_block, IPAD ^ OPAD);
    let (inner, outer) = H::first_block_pair(ipad_block, opad_block);
    wipe_bytes(opad_block);
    Hmac {
        inner: H::after_first_block(inner),
        outer: KeyedState(outer),
    }
}
