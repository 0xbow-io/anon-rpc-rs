#![forbid(unsafe_code)]

use core::fmt;

use crate::hash::HashFunction;
use crate::wipe::{wipe_bytes, wipe_frames};

pub const MGF1_MAX_BLOCKS: u64 = 1 << 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskTooLong;

impl fmt::Display for MaskTooLong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("MGF1 mask longer than 2^32 hash outputs")
    }
}

impl core::error::Error for MaskTooLong {}

pub fn mgf1<H: HashFunction>(seed: &[u8], mask: &mut [u8]) -> Result<(), MaskTooLong> {
    check_len::<H>(mask.len())?;
    mask.fill(0);
    let masked = mask_xor::<H>(seed, mask);
    wipe_frames();
    masked
}

pub fn mgf1_xor<H: HashFunction>(seed: &[u8], data: &mut [u8]) -> Result<(), MaskTooLong> {
    let masked = mask_xor::<H>(seed, data);
    wipe_frames();
    masked
}

#[expect(
    clippy::indexing_slicing,
    reason = "`Mgf1P.mgf1_xor_spec` proves every index in bounds"
)]
#[inline]
fn mask_xor<H: HashFunction>(seed: &[u8], data: &mut [u8]) -> Result<(), MaskTooLong> {
    check_len::<H>(data.len())?;
    let mut seeded = H::new();
    seeded.update_unwiped(seed);
    if H::counter_pairs_available() {
        seeded.xor_counter_pairs(data);
        return Ok(());
    }
    let mut counter: u64 = 0;
    let mut offset = 0;
    while offset < data.len() {
        let mut hasher = seeded.clone();
        assert!(
            counter < MGF1_MAX_BLOCKS,
            "the length bound keeps the counter in four octets"
        );
        #[expect(
            clippy::cast_possible_truncation,
            reason = "the assertion above keeps the counter below 2^32"
        )]
        let c = counter as u32;
        hasher.update_unwiped(&c.to_be_bytes());
        let mut block = hasher.finalize_unwiped();
        let take = min(H::OUTPUT_LEN, data.len() - offset);
        let mut i = 0;
        // Bound: one iteration for each byte of `data` the digest covers.
        while i < take {
            data[offset + i] ^= block.as_ref()[i];
            i += 1;
        }
        wipe_bytes(block.as_mut());
        offset += take;
        counter += 1;
    }
    Ok(())
}

#[inline]
fn check_len<H: HashFunction>(len: usize) -> Result<(), MaskTooLong> {
    if len as u64 > MGF1_MAX_BLOCKS * H::OUTPUT_LEN as u64 {
        Err(MaskTooLong)
    } else {
        Ok(())
    }
}

#[inline]
const fn min(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}
