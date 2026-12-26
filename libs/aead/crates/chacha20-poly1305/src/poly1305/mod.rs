pub const KEY_BYTES: usize = 32;
pub const TAG_BYTES: usize = 16;
pub const BLOCK_BYTES: usize = 16;

#[cfg(target_pointer_width = "64")]
pub(crate) type Accumulator = Limbs64;
#[cfg(not(target_pointer_width = "64"))]
pub(crate) type Accumulator = Limbs26;

#[cfg(any(
    not(target_pointer_width = "64"),
    feature = "kat",
    chacha20_poly1305_extraction
))]
mod limbs26;
#[cfg(any(
    target_pointer_width = "64",
    feature = "kat",
    chacha20_poly1305_extraction
))]
mod limbs64;

#[cfg(any(
    not(target_pointer_width = "64"),
    feature = "kat",
    chacha20_poly1305_extraction
))]
pub(crate) use limbs26::Limbs26;
#[cfg(any(
    target_pointer_width = "64",
    feature = "kat",
    chacha20_poly1305_extraction
))]
pub(crate) use limbs64::Limbs64;

#[expect(
    clippy::indexing_slicing,
    reason = "`Poly1305.pad_block_spec` proves every index in bounds"
)]
pub(crate) fn pad_block(chunk: &[u8]) -> [u8; BLOCK_BYTES] {
    assert!(
        chunk.len() < BLOCK_BYTES,
        "a partial block is under 16 octets"
    );
    let mut block = [0u8; BLOCK_BYTES];
    let mut i = 0;
    // Bound: one octet per iteration, at most `BLOCK_BYTES` as asserted above.
    while i < chunk.len() {
        block[i] = chunk[i];
        i += 1;
    }
    block[chunk.len()] = 1;
    block
}

#[cfg(feature = "kat")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Wide {
    pub(crate) low: u128,
    pub(crate) high: u128,
}

#[cfg(feature = "kat")]
impl Wide {
    pub(crate) fn from_limbs(limbs: &[(u64, u32)]) -> Self {
        let mut out = Self { low: 0, high: 0 };
        for &(limb, shift) in limbs {
            let wide = u128::from(limb);
            let (low, carry) = out.low.overflowing_add(wide << shift);
            out.low = low;
            out.high += u128::from(carry);
            if shift > 64 {
                out.high += wide >> (128 - shift);
            }
        }
        out
    }

    pub(crate) fn to_be17(self) -> [u8; 17] {
        let mut out = [0u8; 17];
        out[0] = self.high.to_le_bytes()[0];
        out[1..].copy_from_slice(&self.low.to_be_bytes());
        out
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`Poly1305.absorb_spec` proves every index in bounds"
)]
pub(crate) fn absorb(acc: &mut Accumulator, message: &[u8]) {
    let len = message.len();
    let mut offset = 0;
    // Bound: one block per iteration, at most `len / 16` iterations.
    while len - offset >= BLOCK_BYTES {
        acc.block(message, offset, true);
        offset += BLOCK_BYTES;
    }
    if offset < len {
        acc.block(&pad_block(&message[offset..]), 0, false);
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`Aead.absorb_padded_spec` proves every index in bounds"
)]
pub(crate) fn absorb_padded(acc: &mut Accumulator, data: &[u8]) {
    let len = data.len();
    let mut offset = 0;
    // Bound: one block per iteration, at most `len / 16` iterations.
    while len - offset >= BLOCK_BYTES {
        acc.block(data, offset, true);
        offset += BLOCK_BYTES;
    }
    if offset < len {
        let mut block = [0u8; BLOCK_BYTES];
        let mut i = 0;
        // Bound: one octet per iteration, fewer than `BLOCK_BYTES` since the loop above leaves
        // less than a block.
        while offset + i < len {
            block[i] = data[offset + i];
            i += 1;
        }
        acc.block(&block, 0, true);
    }
}

pub fn mac(key: &[u8; KEY_BYTES], message: &[u8]) -> [u8; TAG_BYTES] {
    let mut acc = Accumulator::new(key);
    absorb(&mut acc, message);
    acc.tag()
}
