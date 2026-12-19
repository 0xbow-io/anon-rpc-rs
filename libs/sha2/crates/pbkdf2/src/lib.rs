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

use sha2_hmac::{HashFunction, Hmac};

use crate::wipe::{wipe_bytes, wipe_frames};

mod wipe;

pub const PBKDF2_MAX_BLOCKS: u64 = (1 << 32) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pbkdf2Error {
    OutputTooLong,
    NoIterations,
}

impl fmt::Display for Pbkdf2Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::OutputTooLong => "PBKDF2 derived key longer than 2^32 - 1 hash outputs",
            Self::NoIterations => {
                "PBKDF2 iteration count is zero; RFC 8018 takes a positive count, so pass at least 1"
            }
        })
    }
}

impl core::error::Error for Pbkdf2Error {}

pub fn pbkdf2<H: HashFunction>(
    password: &[u8],
    salt: &[u8],
    iterations: u32,
    output: &mut [u8],
) -> Result<(), Pbkdf2Error> {
    if iterations == 0 {
        return Err(Pbkdf2Error::NoIterations);
    }
    if !length_accepted::<H>(output.len()) {
        return Err(Pbkdf2Error::OutputTooLong);
    }
    let prf = Hmac::<H>::new_unwiped(password);
    let mut salted = prf.clone();
    salted.update_unwiped(salt);
    derive(&prf, &salted, iterations, output);
    wipe_frames();
    Ok(())
}

#[doc(hidden)]
#[inline]
pub fn length_accepted<H: HashFunction>(len: usize) -> bool {
    len as u64 <= PBKDF2_MAX_BLOCKS * H::OUTPUT_LEN as u64
}

#[doc(hidden)]
#[expect(
    clippy::indexing_slicing,
    reason = "`Pbkdf2P.derive_spec` proves every range in bounds"
)]
pub fn derive<H: HashFunction>(
    prf: &Hmac<H>,
    salted: &Hmac<H>,
    iterations: u32,
    output: &mut [u8],
) {
    assert!(
        length_accepted::<H>(output.len()),
        "the caller checked the length"
    );
    let mut index: u64 = 0;
    let mut offset = 0;
    while offset < output.len() {
        assert!(
            index < PBKDF2_MAX_BLOCKS,
            "the length check bounds the blocks"
        );
        index += 1;
        #[expect(
            clippy::cast_possible_truncation,
            reason = "the assertion above keeps the index below 2^32"
        )]
        let mut block = block(prf, salted, iterations, index as u32);
        let take = min(H::OUTPUT_LEN, output.len() - offset);
        output[offset..offset + take].copy_from_slice(&block.as_ref()[..take]);
        wipe_bytes(block.as_mut());
        offset += take;
    }
}

#[doc(hidden)]
#[inline(never)]
pub fn block<H: HashFunction>(
    prf: &Hmac<H>,
    salted: &Hmac<H>,
    iterations: u32,
    index: u32,
) -> H::Digest {
    let mut first = salted.clone();
    first.update_unwiped(&index.to_be_bytes());
    let mut u = first.finalize_unwiped();
    let mut t = u;
    let chained = iterations > 1 && prf.chain(&mut u, &mut t, iterations - 1);
    if !chained {
        let mut j = 1;
        // Bound: the iteration count, a `u32`.
        while j < iterations {
            let mut next = prf.clone();
            next.update_unwiped(u.as_ref());
            let mut next_u = next.finalize_unwiped();
            xor_into(t.as_mut(), next_u.as_ref());
            u = next_u;
            wipe_bytes(next_u.as_mut());
            j += 1;
        }
    }
    wipe_bytes(u.as_mut());
    t
}

#[expect(
    clippy::indexing_slicing,
    reason = "`Pbkdf2P.xor_into_spec` proves every index in bounds"
)]
fn xor_into(t: &mut [u8], u: &[u8]) {
    let len = min(t.len(), u.len());
    let mut i = 0;
    // Bound: one iteration for each octet of the digest.
    while i < len {
        t[i] ^= u[i];
        i += 1;
    }
}

#[inline]
const fn min(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}
