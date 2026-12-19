use ct_wipe::Wipe;

use crate::Error;

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
mod neon;
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod simd128;

pub const KEY_BYTES: usize = 32;
pub const NONCE_BYTES: usize = 12;
pub const BLOCK_BYTES: usize = 64;
pub const BLOCKS: u64 = 1 << 32;

const STATE_WORDS: usize = 16;
const KEY_WORDS: usize = 8;
const NONCE_WORDS: usize = 3;
const DOUBLE_ROUNDS: usize = 10;
const CONSTANTS: [u32; 4] = [0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574];

pub(crate) type State = [u32; STATE_WORDS];

pub(crate) struct KeyWords(pub(crate) [u32; KEY_WORDS]);

impl KeyWords {
    #[expect(
        clippy::indexing_slicing,
        reason = "`Encrypt.key_words_new_spec` proves every index in bounds"
    )]
    pub(crate) fn new(key: &[u8; KEY_BYTES]) -> Self {
        let mut words = [0u32; KEY_WORDS];
        let mut i = 0;
        // Bound: `KEY_WORDS` iterations.
        while i < KEY_WORDS {
            words[i] = le32(key, 4 * i);
            i += 1;
        }
        Self(words)
    }
}

impl Drop for KeyWords {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`Keystream.le32_spec` proves the range in bounds when `at + 4` octets are, as at every call"
)]
pub(crate) fn le32(bytes: &[u8], at: usize) -> u32 {
    let mut word = [0u8; 4];
    word.copy_from_slice(&bytes[at..at + 4]);
    u32::from_le_bytes(word)
}

pub(crate) fn nonce_words(nonce: &[u8; NONCE_BYTES]) -> [u32; NONCE_WORDS] {
    [le32(nonce, 0), le32(nonce, 4), le32(nonce, 8)]
}

#[inline]
pub(crate) fn quarter_round(a: u32, b: u32, c: u32, d: u32) -> (u32, u32, u32, u32) {
    let a = a.wrapping_add(b);
    let d = (d ^ a).rotate_left(16);
    let c = c.wrapping_add(d);
    let b = (b ^ c).rotate_left(12);
    let a = a.wrapping_add(b);
    let d = (d ^ a).rotate_left(8);
    let c = c.wrapping_add(d);
    let b = (b ^ c).rotate_left(7);
    (a, b, c, d)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`ChaCha20.qround_spec` proves every index in bounds"
)]
pub(crate) fn qround(state: &mut State, ia: usize, ib: usize, ic: usize, id: usize) {
    let (a, b, c, d) = quarter_round(state[ia], state[ib], state[ic], state[id]);
    state[ia] = a;
    state[ib] = b;
    state[ic] = c;
    state[id] = d;
}

#[inline]
pub(crate) fn init_state(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
) -> State {
    [
        CONSTANTS[0],
        CONSTANTS[1],
        CONSTANTS[2],
        CONSTANTS[3],
        key[0],
        key[1],
        key[2],
        key[3],
        key[4],
        key[5],
        key[6],
        key[7],
        counter,
        nonce[0],
        nonce[1],
        nonce[2],
    ]
}

#[inline]
pub(crate) fn rounds(input: &State) -> State {
    let mut s = *input;
    let mut i = 0;
    // Bound: `DOUBLE_ROUNDS` iterations.
    while i < DOUBLE_ROUNDS {
        qround(&mut s, 0, 4, 8, 12);
        qround(&mut s, 1, 5, 9, 13);
        qround(&mut s, 2, 6, 10, 14);
        qround(&mut s, 3, 7, 11, 15);
        qround(&mut s, 0, 5, 10, 15);
        qround(&mut s, 1, 6, 11, 12);
        qround(&mut s, 2, 7, 8, 13);
        qround(&mut s, 3, 4, 9, 14);
        i += 1;
    }
    s
}

#[cfg(any(
    not(all(target_arch = "aarch64", target_feature = "neon")),
    feature = "kat",
    chacha20_poly1305_extraction
))]
#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`ChaCha20.block_state_spec` proves every index in bounds"
)]
pub(crate) fn block_state(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
) -> State {
    let input = init_state(key, counter, nonce);
    let mut s = rounds(&input);
    let mut i = 0;
    // Bound: `STATE_WORDS` iterations.
    while i < STATE_WORDS {
        s[i] = s[i].wrapping_add(input[i]);
        i += 1;
    }
    s
}

#[cfg(feature = "kat")]
#[expect(
    clippy::indexing_slicing,
    reason = "both arrays are indexed by constants below their length"
)]
pub(crate) fn block(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
) -> [u8; BLOCK_BYTES] {
    let mut s = block_state(key, counter, nonce);
    let mut out = [0u8; BLOCK_BYTES];
    let mut i = 0;
    // Bound: `STATE_WORDS` iterations.
    while i < STATE_WORDS {
        let w = s[i].to_le_bytes();
        out[4 * i] = w[0];
        out[4 * i + 1] = w[1];
        out[4 * i + 2] = w[2];
        out[4 * i + 3] = w[3];
        i += 1;
    }
    s.wipe();
    out
}

#[cfg(any(
    not(all(target_arch = "aarch64", target_feature = "neon")),
    feature = "kat",
    chacha20_poly1305_extraction
))]
#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Keystream.xor_block_spec` proves every index in bounds"
)]
fn xor_block(s: &State, chunk: &mut [u8]) {
    assert!(chunk.len() <= BLOCK_BYTES, "a chunk is at most one block");
    let mut i = 0;
    // Bound: one octet per iteration, at most `BLOCK_BYTES` as asserted above.
    while i < chunk.len() {
        chunk[i] ^= s[i / 4].to_le_bytes()[i % 4];
        i += 1;
    }
}

#[cfg(any(
    not(all(target_arch = "aarch64", target_feature = "neon")),
    feature = "kat",
    chacha20_poly1305_extraction
))]
#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Keystream.xor_full_block_spec` proves every index in bounds"
)]
fn xor_full_block(s: &State, chunk: &mut [u8]) {
    assert!(chunk.len() == BLOCK_BYTES, "a full chunk is one block");
    let mut i = 0;
    // Bound: `STATE_WORDS` iterations.
    while i < STATE_WORDS {
        let w = (le32(chunk, 4 * i) ^ s[i]).to_le_bytes();
        chunk[4 * i] = w[0];
        chunk[4 * i + 1] = w[1];
        chunk[4 * i + 2] = w[2];
        chunk[4 * i + 3] = w[3];
        i += 1;
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[inline]
pub(crate) fn holds_row(len: usize, at: usize) -> bool {
    at <= len && len - at >= 16
}

pub(crate) fn blocks_for(len: usize) -> u64 {
    (len as u64).div_ceil(BLOCK_BYTES as u64)
}

pub(crate) fn fits(counter: u32, len: usize) -> bool {
    u64::from(counter) + blocks_for(len) <= BLOCKS
}

pub(crate) fn xor_keystream(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
    buffer: &mut [u8],
) {
    assert!(
        fits(counter, buffer.len()),
        "the keystream stays within the block counter"
    );
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    neon::xor_keystream(key, counter, nonce, buffer);
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    #[expect(
        clippy::expect_used,
        clippy::indexing_slicing,
        reason = "`Wasm32.xor_keystream_spec` proves that neither panics"
    )]
    {
        let done = simd128::xor_passes(key, counter, nonce, buffer);
        let blocks = u32::try_from(done / BLOCK_BYTES).expect("the keystream fits the counter");
        xor_keystream_portable(
            key,
            counter.wrapping_add(blocks),
            nonce,
            &mut buffer[done..],
        );
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_feature = "neon"),
        all(target_arch = "wasm32", target_feature = "simd128")
    )))]
    xor_keystream_portable(key, counter, nonce, buffer);
}

#[cfg(any(
    not(all(target_arch = "aarch64", target_feature = "neon")),
    feature = "kat",
    chacha20_poly1305_extraction
))]
#[expect(
    clippy::indexing_slicing,
    reason = "`Keystream.xor_keystream_portable_spec` proves every index in bounds"
)]
pub(crate) fn xor_keystream_portable(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
    buffer: &mut [u8],
) {
    assert!(
        fits(counter, buffer.len()),
        "the keystream stays within the block counter"
    );
    let len = buffer.len();
    let mut counter = counter;
    let mut offset = 0;
    // Bound: one block per iteration, at most `len / 64` iterations, bounded by the buffer.
    while len - offset >= BLOCK_BYTES {
        let mut s = block_state(key, counter, nonce);
        xor_full_block(&s, &mut buffer[offset..offset + BLOCK_BYTES]);
        s.wipe();
        counter = counter.wrapping_add(1);
        offset += BLOCK_BYTES;
    }
    if offset < len {
        let mut s = block_state(key, counter, nonce);
        xor_block(&s, &mut buffer[offset..]);
        s.wipe();
    }
}

pub(crate) fn first_half_block(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
) -> [u8; 32] {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    {
        neon::first_half_block(key, counter, nonce)
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
    {
        first_half_block_portable(key, counter, nonce)
    }
}

#[cfg(any(
    not(all(target_arch = "aarch64", target_feature = "neon")),
    feature = "kat",
    chacha20_poly1305_extraction
))]
#[expect(
    clippy::indexing_slicing,
    reason = "`X86.first_half_block_portable_spec` proves every index in bounds"
)]
pub(crate) fn first_half_block_portable(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
) -> [u8; 32] {
    let mut s = block_state(key, counter, nonce);
    let mut out = [0u8; 32];
    let mut i = 0;
    // Bound: eight words, the first half of the block.
    while i < 8 {
        let w = s[i].to_le_bytes();
        out[4 * i] = w[0];
        out[4 * i + 1] = w[1];
        out[4 * i + 2] = w[2];
        out[4 * i + 3] = w[3];
        i += 1;
    }
    s.wipe();
    out
}

pub(crate) fn hchacha20(key: &[u32; KEY_WORDS], nonce: &[u8; 16]) -> KeyWords {
    let mut input = init_state(
        key,
        le32(nonce, 0),
        &[le32(nonce, 4), le32(nonce, 8), le32(nonce, 12)],
    );
    let out = hchacha_rows_portable(&input);
    input.wipe();
    out
}

fn hchacha_rows_portable(input: &State) -> KeyWords {
    let mut s = rounds(input);
    let out = KeyWords([s[0], s[1], s[2], s[3], s[12], s[13], s[14], s[15]]);
    s.wipe();
    out
}

pub fn apply_keystream(
    key: &[u8; KEY_BYTES],
    counter: u32,
    nonce: &[u8; NONCE_BYTES],
    buffer: &mut [u8],
) -> Result<(), Error> {
    if !fits(counter, buffer.len()) {
        return Err(Error::CounterExhausted);
    }
    let key = KeyWords::new(key);
    xor_keystream(&key.0, counter, &nonce_words(nonce), buffer);
    Ok(())
}
