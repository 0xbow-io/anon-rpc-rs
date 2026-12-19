#![forbid(unsafe_code)]

use crate::wipe::{wipe_block32, wipe_bytes, wipe_frames, wipe_portable_frames, wipe_words32};

pub const SHA256_BLOCK_LEN: usize = 64;

pub const SHA256_LEN: usize = 32;

pub const SHA224_LEN: usize = 28;

pub(crate) const ROUNDS: usize = 64;

const LENGTH_FIELD: usize = 8;

pub(crate) const K: [u32; ROUNDS] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

pub const SHA224_IV: [u32; 8] = [
    0xc105_9ed8,
    0x367c_d507,
    0x3070_dd17,
    0xf70e_5939,
    0xffc0_0b31,
    0x6858_1511,
    0x64f9_8fa7,
    0xbefa_4fa4,
];

pub const SHA256_IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

#[inline]
pub fn sha256_compress(state: &mut [u32; 8], blocks: &[[u8; SHA256_BLOCK_LEN]]) {
    compress(state, blocks.as_flattened());
    wipe_frames();
}

#[doc(hidden)]
#[inline]
pub fn sha256_compress_unwiped(state: &mut [u32; 8], blocks: &[[u8; SHA256_BLOCK_LEN]]) {
    compress(state, blocks.as_flattened());
}

#[inline]
pub fn sha256_compress_portable(state: &mut [u32; 8], blocks: &[[u8; SHA256_BLOCK_LEN]]) {
    compress_portable(state, blocks.as_flattened());
    wipe_portable_frames();
}

#[inline]
pub(crate) fn compress(state: &mut [u32; 8], data: &[u8]) {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::hw::aarch64::sha256_available() {
        crate::hw::aarch64::sha256_compress(state, data);
        return;
    }
    #[cfg(target_arch = "x86_64")]
    if crate::hw::x86::sha256_available() {
        crate::hw::x86::sha256_compress(state, data);
        return;
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    if crate::hw::wasm32::sha256_available() {
        crate::hw::wasm32::sha256_compress(state, data);
        return;
    }
    compress_portable(state, data);
}

#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    reason = "`C256.compress_portable_spec` proves every block in bounds"
)]
pub(crate) fn compress_portable(state: &mut [u32; 8], data: &[u8]) {
    assert!(
        data.len().is_multiple_of(SHA256_BLOCK_LEN),
        "the compression takes whole blocks"
    );
    let mut offset = 0;
    // Bound: `offset` grows by a block each iteration, up to the length of `data`.
    while offset < data.len() {
        compress_block(state, &data[offset..offset + SHA256_BLOCK_LEN]);
        offset += SHA256_BLOCK_LEN;
    }
}

#[inline]
fn ch(x: u32, y: u32, z: u32) -> u32 {
    #[cfg(any(target_arch = "aarch64", target_arch = "arm"))]
    {
        (x & y) ^ (!x & z)
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "arm")))]
    {
        ((y ^ z) & x) ^ z
    }
}

#[inline]
fn big_sigma0(x: u32) -> u32 {
    x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22)
}

#[inline]
fn big_sigma1(x: u32) -> u32 {
    x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25)
}

#[inline]
fn small_sigma0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

#[inline]
fn small_sigma1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

#[derive(Clone, Copy)]
pub(crate) struct Vars {
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    e: u32,
    f: u32,
    g: u32,
    h: u32,
    bc: u32,
}

impl Vars {
    #[inline]
    pub(crate) fn new(state: &[u32; 8]) -> Self {
        Self {
            a: state[0],
            b: state[1],
            c: state[2],
            d: state[3],
            e: state[4],
            f: state[5],
            g: state[6],
            h: state[7],
            bc: state[1] ^ state[2],
        }
    }

    #[inline]
    pub(crate) fn add_to(self, state: &mut [u32; 8]) {
        assert!(
            self.bc == self.b ^ self.c,
            "the carry is the last round's a ⊕ b"
        );
        state[0] = state[0].wrapping_add(self.a);
        state[1] = state[1].wrapping_add(self.b);
        state[2] = state[2].wrapping_add(self.c);
        state[3] = state[3].wrapping_add(self.d);
        state[4] = state[4].wrapping_add(self.e);
        state[5] = state[5].wrapping_add(self.f);
        state[6] = state[6].wrapping_add(self.g);
        state[7] = state[7].wrapping_add(self.h);
    }
}

#[expect(
    clippy::inline_always,
    reason = "each of the rounds written out must inline, or the variables go through memory"
)]
#[inline(always)]
pub(crate) fn round(v: Vars, kw: u32) -> Vars {
    let t1 =
        v.h.wrapping_add(big_sigma1(v.e))
            .wrapping_add(ch(v.e, v.f, v.g))
            .wrapping_add(kw);
    let ab = v.a ^ v.b;
    let t2 = big_sigma0(v.a).wrapping_add((ab & v.bc) ^ v.b);
    let e = v.d.wrapping_add(t1);
    Vars {
        a: t1.wrapping_add(t2),
        b: v.a,
        c: v.b,
        d: v.c,
        e,
        f: v.e,
        g: v.f,
        h: v.g,
        bc: ab,
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C256.word_spec` proves every index in bounds"
)]
#[expect(
    clippy::inline_always,
    reason = "inlined at a constant `t`, the slot indices fold and `w` stays in registers"
)]
#[inline(always)]
fn word(w: &mut [u32; 16], t: usize) -> u32 {
    let i = t % 16;
    if t >= 16 {
        w[i] = small_sigma1(w[(i + 14) % 16])
            .wrapping_add(w[(i + 9) % 16])
            .wrapping_add(small_sigma0(w[(i + 1) % 16]))
            .wrapping_add(w[i]);
    }
    w[i]
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C256.step_spec` proves the round below `ROUNDS`, as at every call"
)]
#[expect(
    clippy::inline_always,
    reason = "inlined at a constant `t`, the slot indices fold and `w` stays in registers"
)]
#[inline(always)]
fn step(v: Vars, w: &mut [u32; 16], k: &[u32; ROUNDS], t: usize) -> Vars {
    round(v, k[t].wrapping_add(word(w, t)))
}

macro_rules! steps {
    ($v:ident, $w:ident, $k:ident; $($t:literal)*) => {
        $( $v = step($v, &mut $w, $k, $t); )*
    };
}

#[inline]
fn round_constants() -> &'static [u32; ROUNDS] {
    #[cfg(any(target_arch = "aarch64", target_arch = "arm"))]
    {
        core::hint::black_box(&K)
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "arm")))]
    {
        &K
    }
}

#[inline]
fn compress_block(state: &mut [u32; 8], block: &[u8]) {
    let k = round_constants();
    let mut w = load_block(block);
    let mut v = Vars::new(state);
    #[rustfmt::skip]
    steps!(v, w, k;
        0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32
        33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62
        63
    );
    v.add_to(state);
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C256.load_block_spec` proves every index in bounds"
)]
#[inline]
fn load_block(block: &[u8]) -> [u32; 16] {
    let b = &block[..SHA256_BLOCK_LEN];
    let mut w = [0u32; 16];
    let mut i = 0;
    // Bound: one iteration for each of the 16 words.
    while i < 16 {
        w[i] = u32::from_be_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
        i += 1;
    }
    w
}

#[derive(Clone)]
pub(crate) struct Engine {
    state: [u32; 8],
    buffer: [u8; SHA256_BLOCK_LEN],
    buffered: usize,
    blocks: u64,
}

impl Engine {
    pub(crate) const fn new(iv: [u32; 8], blocks: u64) -> Self {
        Self {
            state: iv,
            buffer: [0; SHA256_BLOCK_LEN],
            buffered: 0,
            blocks,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`C256.update_spec` proves every range in bounds"
    )]
    #[inline]
    pub(crate) fn update(&mut self, data: &[u8]) {
        assert!(
            self.buffered < SHA256_BLOCK_LEN,
            "the buffer holds less than a block"
        );
        let mut data = data;
        if self.buffered > 0 {
            let take = min(SHA256_BLOCK_LEN - self.buffered, data.len());
            self.buffer[self.buffered..self.buffered + take].copy_from_slice(&data[..take]);
            self.buffered += take;
            data = &data[take..];
            if self.buffered < SHA256_BLOCK_LEN {
                return;
            }
            compress(&mut self.state, &self.buffer);
            self.blocks += 1;
            self.buffer = [0; SHA256_BLOCK_LEN];
            self.buffered = 0;
        }
        let whole = data.len() - data.len() % SHA256_BLOCK_LEN;
        if whole > 0 {
            compress(&mut self.state, &data[..whole]);
            self.blocks += (whole / SHA256_BLOCK_LEN) as u64;
        }
        let rest = &data[whole..];
        if !rest.is_empty() {
            self.buffer[..rest.len()].copy_from_slice(rest);
        }
        self.buffered = rest.len();
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`C256.finalize_spec` proves every index in bounds"
    )]
    pub(crate) fn finalize(&mut self) {
        let bits = (self.blocks * SHA256_BLOCK_LEN as u64 + self.buffered as u64).wrapping_mul(8);
        let end = SHA256_BLOCK_LEN - LENGTH_FIELD;
        self.buffer[self.buffered] = 0x80;
        if self.buffered >= end {
            compress(&mut self.state, &self.buffer);
            self.buffer.fill(0);
        }
        self.buffer[end..].copy_from_slice(&bits.to_be_bytes());
        compress(&mut self.state, &self.buffer);
    }
}

impl Drop for Engine {
    fn drop(&mut self) {
        wipe_words32(&mut self.state);
        wipe_bytes(&mut self.buffer);
    }
}

#[inline]
const fn min(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C256.digest_bytes_spec` proves every range in bounds for a digest of at most 32 bytes"
)]
#[inline]
pub(crate) fn digest_bytes<const N: usize>(state: &[u32; 8]) -> [u8; N] {
    let mut full = [0u8; 32];
    let mut i = 0;
    // Bound: one iteration for each of the 8 words.
    while i < 8 {
        full[4 * i..4 * i + 4].copy_from_slice(&state[i].to_be_bytes());
        i += 1;
    }
    let mut out = [0u8; N];
    out.copy_from_slice(&full[..N]);
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C256.finish_spec` proves every index in bounds"
)]
#[inline]
fn finish_second_block<const N: usize>(state: &[u32; 8], tail: &[u8; N]) -> [u8; N] {
    let end = SHA256_BLOCK_LEN - LENGTH_FIELD;
    assert!(N < end, "the tail and its padding fit one block");
    let mut last = [0u8; SHA256_BLOCK_LEN];
    last[..N].copy_from_slice(tail);
    last[N] = 0x80;
    let bits = (SHA256_BLOCK_LEN + N) as u64 * 8;
    last[end..].copy_from_slice(&bits.to_be_bytes());
    let mut hash = *state;
    compress(&mut hash, &last);
    let digest = digest_bytes::<N>(&hash);
    wipe_words32(&mut hash);
    wipe_bytes(&mut last);
    digest
}

macro_rules! hasher {
    ($(#[$doc:meta])* $name:ident, $iv:expr, $len:expr, $oneshot:ident, $what:literal) => {
        $(#[$doc])*
        #[derive(Clone)]
        pub struct $name {
            engine: Engine,
        }

        impl $name {
            #[doc = concat!("A ", $what, " hasher with nothing absorbed.")]
            pub const fn new() -> Self {
                Self {
                    engine: Engine::new($iv, 0),
                }
            }

            #[doc = concat!(
                "A ", $what, " hasher whose hash value is `state` after `blocks` whole blocks, ",
                "as [`sha256_compress`] leaves it: the rest of a message is then hashed as if ",
                "those blocks had come first."
            )]
            pub const fn from_state(state: [u32; 8], blocks: u64) -> Self {
                Self {
                    engine: Engine::new(state, blocks),
                }
            }

            #[inline]
            pub fn update(&mut self, data: &[u8]) {
                self.engine.update(data);
                wipe_frames();
            }

            #[doc(hidden)]
            #[inline]
            pub fn update_unwiped(&mut self, data: &[u8]) {
                self.engine.update(data);
            }

            #[inline]
            pub fn finalize(mut self) -> [u8; $len] {
                let digest = self.digest();
                wipe_frames();
                digest
            }

            #[doc(hidden)]
            #[inline]
            pub fn finalize_unwiped(&mut self) -> [u8; $len] {
                self.digest()
            }

            #[inline]
            fn digest(&mut self) -> [u8; $len] {
                self.engine.finalize();
                digest_bytes(&self.engine.state)
            }
        }

        impl crate::hash::sealed::Sealed for $name {
            type State = [u32; 8];

            #[inline]
            fn first_block(block: &[u8]) -> Self::State {
                assert!(block.len() == SHA256_BLOCK_LEN, "one whole block");
                let mut state = $iv;
                compress(&mut state, block);
                state
            }

            #[inline]
            fn after_first_block(state: Self::State) -> Self {
                Self::from_state(state, 1)
            }

            #[inline]
            fn finish_second_block(state: &Self::State, tail: &[u8], out: &mut [u8]) {
                let tail: &[u8; $len] = tail.try_into().expect("the tail is one digest");
                out.copy_from_slice(&finish_second_block(state, tail));
            }

            #[inline]
            fn wipe_state(state: &mut Self::State) {
                wipe_words32(state);
            }

            #[inline]
            fn counter_pairs_available() -> bool {
                pair_available()
            }

            #[inline]
            fn xor_counter_pairs(&self, data: &mut [u8]) {
                self.engine.xor_counter_pairs::<$len>(data);
            }

            #[inline]
            fn finish_tail(inner: &Self, outer: &Self::State, out: &mut [u8]) -> bool {
                finish_tail::<$len>(&inner.engine, outer, out)
            }

            #[inline]
            fn hmac_chain(
                inner: &Self,
                outer: &Self::State,
                u: &mut [u8],
                t: &mut [u8],
                count: u32,
            ) -> bool {
                hmac_chain::<$len>(&inner.engine, outer, u, t, count)
            }
        }

        impl Default for $name {
            fn default() -> Self {
                Self::new()
            }
        }

        #[doc = concat!("The ", $what, " digest of `data`.")]
        #[inline]
        pub fn $oneshot(data: &[u8]) -> [u8; $len] {
            let mut engine = Engine::new($iv, 0);
            engine.update(data);
            engine.finalize();
            let digest = digest_bytes(&engine.state);
            wipe_frames();
            digest
        }
    };
}

hasher!(Sha256, SHA256_IV, SHA256_LEN, sha256, "SHA-256");

hasher!(Sha224, SHA224_IV, SHA224_LEN, sha224, "SHA-224");

#[inline]
pub(crate) fn pair_available() -> bool {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::hw::aarch64::sha256_available() {
        return true;
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    if crate::hw::wasm32::sha256_available() {
        return true;
    }
    false
}

#[inline]
pub(crate) fn compress_pair(
    state_a: &mut [u32; 8],
    block_a: &[u8],
    state_b: &mut [u32; 8],
    block_b: &[u8],
) {
    assert!(
        block_a.len() == SHA256_BLOCK_LEN && block_b.len() == SHA256_BLOCK_LEN,
        "one whole block each"
    );
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::hw::aarch64::sha256_available() {
        crate::hw::aarch64::sha256_compress_pair(state_a, block_a, state_b, block_b);
        return;
    }
    compress(state_a, block_a);
    compress(state_b, block_b);
}

#[inline]
pub fn sha256_compress_pair(
    state_a: &mut [u32; 8],
    block_a: &[u8; SHA256_BLOCK_LEN],
    state_b: &mut [u32; 8],
    block_b: &[u8; SHA256_BLOCK_LEN],
) {
    compress_pair(state_a, block_a, state_b, block_b);
    wipe_frames();
}

#[doc(hidden)]
#[inline]
pub fn sha256_compress_pair_unwiped(
    state_a: &mut [u32; 8],
    block_a: &[u8; SHA256_BLOCK_LEN],
    state_b: &mut [u32; 8],
    block_b: &[u8; SHA256_BLOCK_LEN],
) {
    compress_pair(state_a, block_a, state_b, block_b);
}

const DIGEST_TAIL_BITS: u32 = 0x300;

#[inline]
fn hmac_chain<const N: usize>(
    inner: &Engine,
    outer: &[u32; 8],
    u: &mut [u8],
    t: &mut [u8],
    count: u32,
) -> bool {
    let fresh = inner.blocks == 1 && inner.buffered == 0;
    if N != SHA256_LEN || !fresh || u.len() != SHA256_LEN || t.len() != SHA256_LEN {
        return false;
    }
    let mut chained = digest_words(u);
    let mut sum = digest_words(t);
    chain_words(&inner.state, outer, &mut chained, &mut sum, count);
    let mut last = digest_bytes::<SHA256_LEN>(&chained);
    let mut total = digest_bytes::<SHA256_LEN>(&sum);
    u.copy_from_slice(&last);
    t.copy_from_slice(&total);
    wipe_words32(&mut chained);
    wipe_words32(&mut sum);
    wipe_bytes(&mut last);
    wipe_bytes(&mut total);
    true
}

#[inline]
fn finish_tail<const N: usize>(inner: &Engine, outer: &[u32; 8], out: &mut [u8]) -> bool {
    let end = SHA256_BLOCK_LEN - LENGTH_FIELD;
    if N != SHA256_LEN || out.len() != SHA256_LEN || inner.buffered >= end {
        return false;
    }
    let bits = (inner.blocks * SHA256_BLOCK_LEN as u64 + inner.buffered as u64).wrapping_mul(8);
    let mut tag = tail_tag(&inner.state, outer, &inner.buffer, inner.buffered, bits);
    out.copy_from_slice(&tag);
    wipe_bytes(&mut tag);
    true
}

#[inline]
fn tail_tag(
    inner: &[u32; 8],
    outer: &[u32; 8],
    tail: &[u8; SHA256_BLOCK_LEN],
    used: usize,
    bits: u64,
) -> [u8; SHA256_LEN] {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::hw::aarch64::sha256_available() {
        return crate::hw::aarch64::sha256_hmac_tail(inner, outer, tail, used, bits);
    }
    tail_tag_portable(inner, outer, tail, used, bits)
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C256.tail_tag_portable_spec` proves `used` and the length field in bounds"
)]
#[inline]
fn tail_tag_portable(
    inner: &[u32; 8],
    outer: &[u32; 8],
    tail: &[u8; SHA256_BLOCK_LEN],
    used: usize,
    bits: u64,
) -> [u8; SHA256_LEN] {
    let end = SHA256_BLOCK_LEN - LENGTH_FIELD;
    assert!(used < end, "the tail and its padding fit one block");
    let mut block = *tail;
    block[used] ^= 0x80;
    block[end..].copy_from_slice(&bits.to_be_bytes());
    let mut hash = *inner;
    compress(&mut hash, &block);
    let mut digest = digest_bytes::<SHA256_LEN>(&hash);
    let tag = finish_second_block(outer, &digest);
    wipe_bytes(&mut block);
    wipe_words32(&mut hash);
    wipe_bytes(&mut digest);
    tag
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C256.digest_words_spec` proves every index in bounds"
)]
#[inline]
fn digest_words(bytes: &[u8]) -> [u32; 8] {
    let b = &bytes[..SHA256_LEN];
    let mut w = [0u32; 8];
    let mut i = 0;
    // Bound: one iteration for each of the 8 words.
    while i < 8 {
        w[i] = u32::from_be_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
        i += 1;
    }
    w
}

#[inline]
fn chain_words(
    inner: &[u32; 8],
    outer: &[u32; 8],
    chained: &mut [u32; 8],
    sum: &mut [u32; 8],
    count: u32,
) {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::hw::aarch64::sha256_available() {
        (*chained, *sum) = crate::hw::aarch64::sha256_hmac_chain(inner, outer, chained, sum, count);
        return;
    }
    let mut block = [0u32; 16];
    let mut hash = [0u32; 8];
    let mut j = 0;
    // Bound: `count`, a `u32`.
    while j < count {
        block = pad_block(chained);
        hash = *inner;
        compress_words(&mut hash, &block);
        block = pad_block(&hash);
        *chained = *outer;
        compress_words(chained, &block);
        *sum = xor_words(sum, chained);
        j += 1;
    }
    wipe_block32(&mut block);
    wipe_words32(&mut hash);
}

#[inline]
fn pad_block(words: &[u32; 8]) -> [u32; 16] {
    [
        words[0],
        words[1],
        words[2],
        words[3],
        words[4],
        words[5],
        words[6],
        words[7],
        0x8000_0000,
        0,
        0,
        0,
        0,
        0,
        0,
        DIGEST_TAIL_BITS,
    ]
}

#[inline]
fn xor_words(a: &[u32; 8], b: &[u32; 8]) -> [u32; 8] {
    [
        a[0] ^ b[0],
        a[1] ^ b[1],
        a[2] ^ b[2],
        a[3] ^ b[3],
        a[4] ^ b[4],
        a[5] ^ b[5],
        a[6] ^ b[6],
        a[7] ^ b[7],
    ]
}

#[inline(never)]
fn compress_words(state: &mut [u32; 8], words: &[u32; 16]) {
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    if crate::hw::wasm32::sha256_available() {
        crate::hw::wasm32::sha256_compress_words(state, words);
        return;
    }
    let block = block_bytes(words);
    compress(state, &block);
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C256.block_bytes_spec` proves every range in bounds"
)]
#[inline]
fn block_bytes(words: &[u32; 16]) -> [u8; SHA256_BLOCK_LEN] {
    let mut block = [0u8; SHA256_BLOCK_LEN];
    let mut i = 0;
    // Bound: one iteration for each of the 16 words.
    while i < 16 {
        block[4 * i..4 * i + 4].copy_from_slice(&words[i].to_be_bytes());
        i += 1;
    }
    block
}

const COUNTER_LEN: usize = 4;

impl Engine {
    #[expect(
        clippy::indexing_slicing,
        reason = "`C256.counter_pairs_spec` proves every range in bounds"
    )]
    fn xor_counter_pairs<const N: usize>(&self, data: &mut [u8]) {
        let at = self.buffered;
        let end = at + COUNTER_LEN;
        let count = if end < SHA256_BLOCK_LEN - LENGTH_FIELD {
            1
        } else {
            2
        };
        let last = count * SHA256_BLOCK_LEN;
        let bits = (self.blocks * SHA256_BLOCK_LEN as u64 + end as u64).wrapping_mul(8);
        let mut a = [0u8; 2 * SHA256_BLOCK_LEN];
        a[..at].copy_from_slice(&self.buffer[..at]);
        a[end] = 0x80;
        a[last - LENGTH_FIELD..last].copy_from_slice(&bits.to_be_bytes());
        let mut b = a;
        let mut counter: u64 = 0;
        let mut offset = 0;
        while offset < data.len() {
            assert!(
                counter < crate::mgf1::MGF1_MAX_BLOCKS,
                "the length bound keeps the counter in four octets"
            );
            #[expect(
                clippy::cast_possible_truncation,
                reason = "the assertion above keeps the counter below 2^32"
            )]
            let c = counter as u32;
            a[at..end].copy_from_slice(&c.to_be_bytes());
            let mut state_a = self.state;
            if data.len() - offset <= N {
                compress(&mut state_a, &a[..last]);
                xor_digest::<N>(data, offset, &state_a);
                wipe_words32(&mut state_a);
                break;
            }
            b[at..end].copy_from_slice(&(c + 1).to_be_bytes());
            let mut state_b = self.state;
            compress_pair(
                &mut state_a,
                &a[..SHA256_BLOCK_LEN],
                &mut state_b,
                &b[..SHA256_BLOCK_LEN],
            );
            if count == 2 {
                compress_pair(
                    &mut state_a,
                    &a[SHA256_BLOCK_LEN..],
                    &mut state_b,
                    &b[SHA256_BLOCK_LEN..],
                );
            }
            offset = xor_digest::<N>(data, offset, &state_a);
            offset = xor_digest::<N>(data, offset, &state_b);
            wipe_words32(&mut state_a);
            wipe_words32(&mut state_b);
            counter += 2;
        }
        wipe_bytes(&mut a);
        wipe_bytes(&mut b);
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C256.xor_digest_spec` proves every index in bounds"
)]
#[inline]
fn xor_digest<const N: usize>(data: &mut [u8], offset: usize, state: &[u32; 8]) -> usize {
    let mut digest = digest_bytes::<N>(state);
    let take = min(N, data.len() - offset);
    let out = &mut data[offset..offset + take];
    if let Ok(whole) = <&mut [u8; N]>::try_from(&mut *out) {
        let mut i = 0;
        // Bound: one iteration for each byte of the digest.
        while i < N {
            whole[i] ^= digest[i];
            i += 1;
        }
    } else {
        let mut i = 0;
        // Bound: one iteration for each byte of `out`, at most a digest.
        while i < take {
            out[i] ^= digest[i];
            i += 1;
        }
    }
    wipe_bytes(&mut digest);
    offset + take
}
