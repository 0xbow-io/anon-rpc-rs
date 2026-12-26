#![forbid(unsafe_code)]

use crate::permutation::{LANES, State, permute};
use crate::wipe::wipe;

pub const STATE_BYTES: usize = 200;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Domain(u8);

impl Domain {
    pub const SHA3: Self = Self(0x06);
    pub const SHAKE: Self = Self(0x1f);
    pub const CSHAKE: Self = Self(0x04);
    pub const KECCAK: Self = Self(0x01);

    pub const fn new(byte: u8) -> Option<Self> {
        if byte == 0 || byte >= 0x80 {
            None
        } else {
            Some(Self(byte))
        }
    }

    pub const fn byte(self) -> u8 {
        self.0
    }
}

#[derive(Clone)]
pub(crate) struct SpongeCore {
    pub(crate) lanes: State,
    pub(crate) pos: usize,
}

impl SpongeCore {
    pub(crate) const fn new() -> Self {
        Self {
            lanes: [0; LANES],
            pos: 0,
        }
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Sponge.absorb_spec` proves the range in bounds"
    )]
    pub(crate) fn absorb(&mut self, rate: usize, data: &[u8]) {
        assert!(self.pos < rate, "an absorbing sponge sits inside a block");
        let mut done = 0;
        // Bound: each pass absorbs at least one byte of `data`, since `pos < rate` holds at its start.
        while done < data.len() {
            let take = min(rate - self.pos, data.len() - done);
            xor_bytes(&mut self.lanes, self.pos, &data[done..done + take]);
            self.pos += take;
            done += take;
            if self.pos == rate {
                permute(&mut self.lanes);
                self.pos = 0;
            }
        }
    }

    #[inline]
    pub(crate) fn pad(&mut self, rate: usize, domain: Domain) {
        assert!(self.pos < rate, "an absorbing sponge sits inside a block");
        xor_byte(&mut self.lanes, self.pos, domain.0);
        xor_byte(&mut self.lanes, rate - 1, 0x80);
        permute(&mut self.lanes);
        self.pos = 0;
    }

    #[inline]
    pub(crate) fn zero_pad_block(&mut self) {
        if self.pos != 0 {
            permute(&mut self.lanes);
            self.pos = 0;
        }
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Sponge.squeeze_then` proves the range in bounds"
    )]
    pub(crate) fn squeeze(&mut self, rate: usize, out: &mut [u8]) {
        assert!(
            self.pos <= rate,
            "a squeezing sponge sits inside or at the end of a block"
        );
        let mut done = 0;
        // Bound: each pass writes at least one byte of `out`, since the permutation leaves `pos < rate`.
        while done < out.len() {
            if self.pos == rate {
                permute(&mut self.lanes);
                self.pos = 0;
            }
            let take = min(rate - self.pos, out.len() - done);
            read_bytes(&self.lanes, self.pos, &mut out[done..done + take]);
            self.pos += take;
            done += take;
        }
    }

    #[inline]
    pub(crate) fn squeeze_block(&mut self, out: &mut [u8]) {
        let rate = out.len();
        assert!(
            self.pos == 0 || self.pos == rate,
            "a whole-block squeeze starts at a block boundary"
        );
        if self.pos == rate {
            permute(&mut self.lanes);
        }
        read_bytes(&self.lanes, 0, out);
        self.pos = rate;
    }
}

#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sponge.hash_fixed_then` proves both ranges in bounds"
)]
pub(crate) fn hash_fixed<const RATE: usize>(data: &[u8], domain: Domain, out: &mut [u8]) {
    let mut lanes = [0; LANES];
    let mut done = 0;
    // Bound: each pass absorbs one block of `data`.
    while data.len() - done >= RATE {
        xor_message(&mut lanes, &data[done..done + RATE]);
        permute(&mut lanes);
        done += RATE;
    }
    hash_last_block(RATE, &mut lanes, &data[done..], domain, out);
}

#[inline]
pub(crate) fn hash_one_block(rate: usize, data: &[u8], domain: Domain, out: &mut [u8]) {
    hash_last_block(rate, &mut [0; LANES], data, domain, out);
}

#[inline]
fn hash_last_block(rate: usize, lanes: &mut State, tail: &[u8], domain: Domain, out: &mut [u8]) {
    assert!(
        tail.len() < rate && out.len() <= rate,
        "the message tail and the output each fit in one block"
    );
    xor_message(lanes, tail);
    xor_byte(lanes, tail.len(), domain.0);
    xor_byte(lanes, rate - 1, 0x80);
    permute(lanes);
    read_bytes(lanes, 0, out);
    wipe(lanes);
}

#[inline]
const fn min(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sponge.xor_byte_spec` proves the index in range for a byte below 200, as at every call"
)]
pub(crate) fn xor_byte(lanes: &mut State, pos: usize, byte: u8) {
    lanes[pos / 8] ^= u64::from(byte) << (8 * (pos % 8));
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sponge.read_byte_spec` proves both indices in range for a byte below 200, as at every call"
)]
fn read_byte(lanes: &State, pos: usize) -> u8 {
    lanes[pos / 8].to_le_bytes()[pos % 8]
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sponge.xor_bytes_spec` proves every index in range"
)]
pub(crate) fn xor_bytes(lanes: &mut State, offset: usize, bytes: &[u8]) {
    assert!(offset <= STATE_BYTES && bytes.len() <= STATE_BYTES - offset);
    let mut pos = offset;
    let mut i = 0;
    if (pos & 7) != 0 && !bytes.is_empty() {
        let take = min(8 - (pos & 7), bytes.len());
        lanes[pos / 8] ^= partial_lane(bytes, 0, take) << (8 * (pos & 7));
        pos += take;
        i = take;
    }
    // Bound: one lane per pass, at most the 25 lanes the assertion above allows.
    while i + 8 <= bytes.len() {
        lanes[pos / 8] ^= load_lane(bytes, i);
        pos += 8;
        i += 8;
    }
    if i < bytes.len() {
        lanes[pos / 8] ^= partial_lane(bytes, i, bytes.len() - i);
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sponge.xor_message_spec` proves every index in range"
)]
fn xor_message(lanes: &mut State, bytes: &[u8]) {
    assert!(bytes.len() <= STATE_BYTES);
    let mut i = 0;
    // Bound: one lane per pass, at most the 25 lanes the assertion above allows.
    while i + 8 <= bytes.len() {
        lanes[i / 8] ^= load_lane(bytes, i);
        i += 8;
    }
    if i < bytes.len() {
        lanes[i / 8] ^= partial_lane(bytes, i, bytes.len() - i);
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sponge.partial_lane_spec` proves every index in range"
)]
fn partial_lane(bytes: &[u8], i: usize, len: usize) -> u64 {
    assert!(len < 8 && i + len <= bytes.len(), "a part of one lane");
    let mut lane = 0;
    let mut j = 0;
    // Bound: fewer than 8 bytes, which the assertion above checks.
    while j < len {
        lane |= u64::from(bytes[i + j]) << (8 * j);
        j += 1;
    }
    lane
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sponge.read_bytes_spec` proves every index in range"
)]
pub(crate) fn read_bytes(lanes: &State, offset: usize, out: &mut [u8]) {
    assert!(offset <= STATE_BYTES && out.len() <= STATE_BYTES - offset);
    let mut pos = offset;
    let mut i = 0;
    // Bound: fewer than 8 bytes, up to the next lane boundary.
    while i < out.len() && (pos & 7) != 0 {
        out[i] = read_byte(lanes, pos);
        pos += 1;
        i += 1;
    }
    // Bound: one lane per pass, at most the 25 lanes the assertion above allows.
    while i + 8 <= out.len() {
        store_lane(out, i, lanes[pos / 8]);
        pos += 8;
        i += 8;
    }
    // Bound: fewer than 8 bytes after the last whole lane.
    while i < out.len() {
        out[i] = read_byte(lanes, pos);
        pos += 1;
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sponge.load_lane_spec` proves the range in bounds for a whole lane of `bytes`, as at every call"
)]
fn load_lane(bytes: &[u8], i: usize) -> u64 {
    let b = &bytes[i..i + 8];
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sponge.store_lane_eq` proves the range in bounds for a whole lane of `out`, as at every call"
)]
fn store_lane(out: &mut [u8], i: usize, lane: u64) {
    let bytes = lane.to_le_bytes();
    let o = &mut out[i..i + 8];
    o[0] = bytes[0];
    o[1] = bytes[1];
    o[2] = bytes[2];
    o[3] = bytes[3];
    o[4] = bytes[4];
    o[5] = bytes[5];
    o[6] = bytes[6];
    o[7] = bytes[7];
}

#[derive(Clone)]
pub struct Absorbing<const RATE: usize> {
    core: SpongeCore,
}

#[derive(Clone)]
pub struct Squeezing<const RATE: usize> {
    core: SpongeCore,
}

impl<const RATE: usize> Absorbing<RATE> {
    const RATE_IS_VALID: () = assert!(
        RATE > 0 && RATE < STATE_BYTES && RATE.is_multiple_of(8),
        "a rate is a multiple of 8 bytes below 200"
    );

    pub const fn new() -> Self {
        let () = Self::RATE_IS_VALID;
        Self {
            core: SpongeCore::new(),
        }
    }

    pub(crate) fn core_mut(&mut self) -> &mut SpongeCore {
        &mut self.core
    }

    #[inline]
    pub fn absorb(&mut self, data: &[u8]) {
        let permutes = data.len() >= RATE.saturating_sub(self.core.pos);
        self.core.absorb(RATE, data);
        if permutes {
            crate::wipe::wipe_frames();
        }
    }

    #[inline]
    pub(crate) fn absorb_unwiped(&mut self, data: &[u8]) {
        self.core.absorb(RATE, data);
    }

    #[inline]
    pub fn finalize(self, domain: Domain) -> Squeezing<RATE> {
        let squeezing = self.finalize_unwiped(domain);
        crate::wipe::wipe_frames();
        squeezing
    }

    #[inline]
    pub(crate) fn finalize_unwiped(mut self, domain: Domain) -> Squeezing<RATE> {
        self.core.pad(RATE, domain);
        Squeezing {
            core: SpongeCore {
                lanes: self.core.lanes,
                pos: self.core.pos,
            },
        }
    }
}

impl<const RATE: usize> Default for Absorbing<RATE> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const RATE: usize> Squeezing<RATE> {
    #[inline]
    pub fn squeeze(&mut self, out: &mut [u8]) {
        let permutes = out.len() > RATE.saturating_sub(self.core.pos);
        self.core.squeeze(RATE, out);
        if permutes {
            crate::wipe::wipe_frames();
        }
    }

    #[inline]
    pub(crate) fn squeeze_unwiped(&mut self, out: &mut [u8]) {
        self.core.squeeze(RATE, out);
    }

    #[inline]
    pub fn squeeze_block(&mut self, out: &mut [u8; RATE]) {
        let permutes = self.core.pos == RATE;
        self.core.squeeze_block(out);
        if permutes {
            crate::wipe::wipe_frames();
        }
    }
}

impl<const RATE: usize> Drop for Absorbing<RATE> {
    fn drop(&mut self) {
        wipe(&mut self.core.lanes);
    }
}

impl<const RATE: usize> Drop for Squeezing<RATE> {
    fn drop(&mut self) {
        wipe(&mut self.core.lanes);
    }
}
