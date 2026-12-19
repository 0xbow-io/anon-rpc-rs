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

use core::fmt;

use sha2_hmac::{Hmac, Sha256};

use crate::wipe::{wipe_blocks, wipe_bytes, wipe_frames};

mod wipe;

pub type ScryptBlock = [[u32; 4]; 4];

type Row = [u32; 4];

const BLOCK_BYTES: usize = 64;

#[cfg(kani)]
mod proofs;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScryptCost {
    pub log_n: u32,
    pub r: usize,
    pub p: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScryptError {
    Cost,
    ScratchLength,
    OutputTooLong,
}

impl fmt::Display for ScryptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Cost => "scrypt cost outside RFC 7914's range or this target's memory",
            Self::ScratchLength => {
                "scrypt scratch isn't the length the cost needs; pass exactly \
                 `(p + N + 1) * 2r` blocks, the count `ScryptCost::scratch_blocks` returns"
            }
            Self::OutputTooLong => "scrypt derived key longer than 2^32 - 1 hash outputs",
        })
    }
}

impl core::error::Error for ScryptError {}

impl ScryptCost {
    pub fn scratch_blocks(self) -> Result<usize, ScryptError> {
        if self.log_n == 0 || self.log_n >= usize::BITS || self.r == 0 || self.p == 0 {
            return Err(ScryptError::Cost);
        }
        let width = checked(self.r.checked_mul(2))?;
        let lanes = checked(self.p.checked_mul(width))?;
        if !pbkdf2::length_accepted::<Sha256>(checked(lanes.checked_mul(BLOCK_BYTES))?) {
            return Err(ScryptError::Cost);
        }
        let rows = checked((1_usize << self.log_n).checked_add(1))?;
        let blocks = checked(checked(rows.checked_add(self.p))?.checked_mul(width))?;
        checked(blocks.checked_mul(BLOCK_BYTES))?;
        Ok(blocks)
    }
}

fn checked(value: Option<usize>) -> Result<usize, ScryptError> {
    match value {
        Some(value) => Ok(value),
        None => Err(ScryptError::Cost),
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`ScryptP.scrypt_spec` proves every range in bounds"
)]
pub fn scrypt(
    password: &[u8],
    salt: &[u8],
    cost: ScryptCost,
    scratch: &mut [ScryptBlock],
    output: &mut [u8],
) -> Result<(), ScryptError> {
    if scratch.len() != cost.scratch_blocks()? {
        return Err(ScryptError::ScratchLength);
    }
    if !pbkdf2::length_accepted::<Sha256>(output.len()) {
        return Err(ScryptError::OutputTooLong);
    }
    let width = 2 * cost.r;
    let rounds = 1_usize << cost.log_n;
    let prf = Hmac::<Sha256>::new(password);
    let (lanes, rest) = scratch.split_at_mut(cost.p * width);
    let (table, next) = rest.split_at_mut(rounds * width);
    expand(&prf, salt, lanes);
    let mut lane = 0;
    // Bound: `p`, which `scratch_blocks` checked.
    while lane < cost.p {
        ro_mix(
            &mut lanes[lane * width..(lane + 1) * width],
            table,
            next,
            rounds,
        );
        lane += 1;
    }
    let mut salted = prf.clone();
    absorb(&mut salted, lanes);
    pbkdf2::derive(&prf, &salted, 1, output);
    wipe_blocks(scratch);
    wipe_frames();
    Ok(())
}

#[expect(
    clippy::indexing_slicing,
    reason = "`ScryptP.expand_spec` proves every index in bounds"
)]
fn expand(prf: &Hmac<Sha256>, salt: &[u8], lanes: &mut [ScryptBlock]) {
    let mut salted = prf.clone();
    salted.update(salt);
    let mut bytes = [0_u8; BLOCK_BYTES];
    let mut k = 0;
    // Bound: the `p * 2r` blocks of `B`, which `scratch_blocks` keeps below 2^31.
    while k < lanes.len() {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "`scratch_blocks` keeps 2 * k + 2 below 2^32"
        )]
        let index = (2 * k + 1) as u32;
        let mut first = pbkdf2::block(prf, &salted, 1, index);
        let mut second = pbkdf2::block(prf, &salted, 1, index + 1);
        bytes[..32].copy_from_slice(&first);
        bytes[32..].copy_from_slice(&second);
        lanes[k] = block_in(&bytes);
        wipe_bytes(&mut first);
        wipe_bytes(&mut second);
        k += 1;
    }
    wipe_bytes(&mut bytes);
}

#[expect(
    clippy::indexing_slicing,
    reason = "`ScryptP.absorb_spec` proves every index in bounds"
)]
fn absorb(salted: &mut Hmac<Sha256>, lanes: &[ScryptBlock]) {
    let mut bytes = [0_u8; BLOCK_BYTES];
    let mut k = 0;
    // Bound: the `p * 2r` blocks of `B`.
    while k < lanes.len() {
        block_out(&lanes[k], &mut bytes);
        salted.update(&bytes);
        k += 1;
    }
    wipe_bytes(&mut bytes);
}

#[expect(
    clippy::indexing_slicing,
    reason = "`ScryptP.ro_mix_spec` proves every range in bounds"
)]
fn ro_mix(
    lane: &mut [ScryptBlock],
    table: &mut [ScryptBlock],
    next: &mut [ScryptBlock],
    rounds: usize,
) {
    let width = lane.len();
    assert!(
        rounds >= 2
            && rounds.is_power_of_two()
            && table.len() == rounds * width
            && next.len() == width,
        "scrypt lays the table out as `N` lanes"
    );
    table[..width].copy_from_slice(lane);
    let mut i = 1;
    // Bound: `N`, which `scratch_blocks` checked.
    while i < rounds {
        let (done, rest) = table.split_at_mut(i * width);
        block_mix(&done[(i - 1) * width..i * width], &mut rest[..width]);
        i += 1;
    }
    block_mix(&table[(rounds - 1) * width..rounds * width], lane);
    let mut k = 0;
    // Bound: `N / 2` pairs of steps.
    while k < rounds / 2 {
        let j = integerify(lane, rounds);
        block_mix_masked(lane, &table[j * width..(j + 1) * width], next);
        let j = integerify(next, rounds);
        block_mix_masked(next, &table[j * width..(j + 1) * width], lane);
        k += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`ScryptP.integerify_spec` proves the index in bounds"
)]
fn integerify(lane: &[ScryptBlock], rounds: usize) -> usize {
    let last = &lane[lane.len() - 1];
    let low = u64::from(last[0][0]) | u64::from(last[3][1]) << 32;
    #[expect(
        clippy::cast_possible_truncation,
        reason = "the mask keeps the value below `N`, a `usize`"
    )]
    let j = (low & (rounds as u64 - 1)) as usize;
    j
}

#[expect(
    clippy::indexing_slicing,
    reason = "`ScryptP.block_mix_spec` proves every index in bounds"
)]
#[inline(never)]
fn block_mix(input: &[ScryptBlock], output: &mut [ScryptBlock]) {
    let half = output.len() / 2;
    assert!(
        half >= 1 && input.len() == 2 * half && output.len() == 2 * half,
        "a lane is 2r blocks"
    );
    let mut state = input[2 * half - 1];
    let mut i = 0;
    // Bound: `r` pairs of blocks.
    while i < half {
        state = salsa20_8(xor_block(&state, &input[2 * i]));
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        {
            output[i] = state;
        }
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        store_rows(&mut output[i], &state);
        state = salsa20_8(xor_block(&state, &input[2 * i + 1]));
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        {
            output[half + i] = state;
        }
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        store_rows(&mut output[half + i], &state);
        i += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`ScryptP.block_mix_masked_spec` proves every index in bounds"
)]
#[inline(never)]
fn block_mix_masked(input: &[ScryptBlock], mask: &[ScryptBlock], output: &mut [ScryptBlock]) {
    let half = output.len() / 2;
    assert!(
        half >= 1 && input.len() == 2 * half && mask.len() == 2 * half && output.len() == 2 * half,
        "a lane is 2r blocks"
    );
    let mut state = masked(&input[2 * half - 1], &mask[2 * half - 1]);
    let mut i = 0;
    // Bound: `r` pairs of blocks.
    while i < half {
        state = salsa20_8(xor_block(&state, &masked(&input[2 * i], &mask[2 * i])));
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        {
            output[i] = state;
        }
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        store_rows(&mut output[i], &state);
        state = salsa20_8(xor_block(
            &state,
            &masked(&input[2 * i + 1], &mask[2 * i + 1]),
        ));
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        {
            output[half + i] = state;
        }
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        store_rows(&mut output[half + i], &state);
        i += 1;
    }
}

#[expect(
    clippy::inline_always,
    reason = "measured: without it the mix runs at less than half speed"
)]
#[inline(always)]
fn masked(block: &ScryptBlock, mask: &ScryptBlock) -> ScryptBlock {
    #[cfg(target_arch = "aarch64")]
    {
        [
            xor_in_general_registers(block[0], mask[0]),
            xor_in_general_registers(block[1], mask[1]),
            xor_in_general_registers(block[2], mask[2]),
            xor_in_general_registers(block[3], mask[3]),
        ]
    }
    #[cfg(not(target_arch = "aarch64"))]
    xor_block(block, mask)
}

#[cfg(target_arch = "aarch64")]
#[expect(
    clippy::inline_always,
    reason = "measured: without it the mix runs at less than half speed"
)]
#[inline(always)]
fn xor_in_general_registers(x: Row, y: Row) -> Row {
    let low = pair(x[0], x[1]) ^ pair(y[0], y[1]);
    let high = pair(x[2], x[3]) ^ pair(y[2], y[3]);
    #[expect(
        clippy::cast_possible_truncation,
        reason = "each cast takes one word of a pair"
    )]
    [
        low as u32,
        (low >> 32) as u32,
        high as u32,
        (high >> 32) as u32,
    ]
}

#[cfg(target_arch = "aarch64")]
#[expect(
    clippy::inline_always,
    reason = "measured: without it the mix runs at less than half speed"
)]
#[inline(always)]
fn pair(low: u32, high: u32) -> u64 {
    ct_choice::hide(u64::from(low) | u64::from(high) << 32)
}

#[expect(
    clippy::inline_always,
    reason = "measured: without it the mix runs at less than half speed"
)]
#[inline(always)]
fn salsa20_8(input: ScryptBlock) -> ScryptBlock {
    let mut a = input[0];
    let mut b = input[1];
    let mut c = input[2];
    let mut d = input[3];
    let mut round = 0;
    // Bound: eight rounds.
    while round < 8 {
        let b1 = xor(b, rotl(add(a, d), 7));
        let c1 = xor(c, rotl(add(b1, a), 9));
        let d1 = xor(d, rotl(add(c1, b1), 13));
        a = xor(a, rotl(add(d1, c1), 18));
        b = [d1[1], d1[2], d1[3], d1[0]];
        c = [c1[2], c1[3], c1[0], c1[1]];
        d = [b1[3], b1[0], b1[1], b1[2]];
        round += 1;
    }
    [
        add(a, input[0]),
        add(b, input[1]),
        add(c, input[2]),
        add(d, input[3]),
    ]
}

#[expect(
    clippy::inline_always,
    reason = "measured: without it the mix runs at less than half speed"
)]
#[inline(always)]
fn add(x: Row, y: Row) -> Row {
    [
        x[0].wrapping_add(y[0]),
        x[1].wrapping_add(y[1]),
        x[2].wrapping_add(y[2]),
        x[3].wrapping_add(y[3]),
    ]
}

#[expect(
    clippy::inline_always,
    reason = "measured: without it the mix runs at less than half speed"
)]
#[inline(always)]
fn xor(x: Row, y: Row) -> Row {
    [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2], x[3] ^ y[3]]
}

#[expect(
    clippy::inline_always,
    reason = "measured: without it the mix runs at less than half speed"
)]
#[inline(always)]
fn rotl(x: Row, bits: u32) -> Row {
    [
        x[0].rotate_left(bits),
        x[1].rotate_left(bits),
        x[2].rotate_left(bits),
        x[3].rotate_left(bits),
    ]
}

#[expect(
    clippy::inline_always,
    reason = "measured: without it the mix runs at less than half speed"
)]
#[inline(always)]
fn xor_block(x: &ScryptBlock, y: &ScryptBlock) -> ScryptBlock {
    [
        xor(x[0], y[0]),
        xor(x[1], y[1]),
        xor(x[2], y[2]),
        xor(x[3], y[3]),
    ]
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline(always)]
#[expect(unsafe_code, reason = "a simd128 store writes through a pointer")]
#[expect(
    clippy::cast_ptr_alignment,
    reason = "`v128.store` takes any alignment"
)]
fn store_rows(output: &mut ScryptBlock, block: &ScryptBlock) {
    use core::arch::wasm32::{u32x4, v128, v128_store};

    // Bound: the four rows of a block.
    for (slot, row) in output.iter_mut().zip(block) {
        let lanes = u32x4(row[0], row[1], row[2], row[3]);
        // SAFETY: `slot` is a `&mut [u32; 4]`, the 16 writable bytes the store writes, and
        // `v128.store` takes any alignment.
        unsafe { v128_store(slot.as_mut_ptr().cast::<v128>(), lanes) };
    }
}

fn block_in(bytes: &[u8; BLOCK_BYTES]) -> ScryptBlock {
    [
        [
            word(bytes, 0),
            word(bytes, 5),
            word(bytes, 10),
            word(bytes, 15),
        ],
        [
            word(bytes, 4),
            word(bytes, 9),
            word(bytes, 14),
            word(bytes, 3),
        ],
        [
            word(bytes, 8),
            word(bytes, 13),
            word(bytes, 2),
            word(bytes, 7),
        ],
        [
            word(bytes, 12),
            word(bytes, 1),
            word(bytes, 6),
            word(bytes, 11),
        ],
    ]
}

#[expect(
    clippy::indexing_slicing,
    reason = "`ScryptP.word_spec` proves every index in bounds"
)]
#[inline]
fn word(bytes: &[u8; BLOCK_BYTES], i: usize) -> u32 {
    u32::from_le_bytes([
        bytes[4 * i],
        bytes[4 * i + 1],
        bytes[4 * i + 2],
        bytes[4 * i + 3],
    ])
}

#[expect(
    clippy::indexing_slicing,
    reason = "`ScryptP.block_out_spec` proves every range in bounds"
)]
fn block_out(block: &ScryptBlock, bytes: &mut [u8; BLOCK_BYTES]) {
    let words = [
        block[0][0],
        block[3][1],
        block[2][2],
        block[1][3],
        block[1][0],
        block[0][1],
        block[3][2],
        block[2][3],
        block[2][0],
        block[1][1],
        block[0][2],
        block[3][3],
        block[3][0],
        block[2][1],
        block[1][2],
        block[0][3],
    ];
    let mut k = 0;
    // Bound: the 16 words of a block.
    while k < 16 {
        bytes[4 * k..4 * k + 4].copy_from_slice(&words[k].to_le_bytes());
        k += 1;
    }
}
