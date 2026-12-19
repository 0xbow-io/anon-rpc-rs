#![forbid(unsafe_code)]

use crate::wipe::{wipe_bytes, wipe_frames, wipe_portable_frames, wipe_words64};

pub const SHA512_BLOCK_LEN: usize = 128;

pub const SHA512_LEN: usize = 64;

pub const SHA384_LEN: usize = 48;

pub const SHA512_256_LEN: usize = 32;

pub const SHA512_224_LEN: usize = 28;

pub(crate) const ROUNDS: usize = 80;

const LENGTH_FIELD: usize = 16;

pub(crate) const K: [u64; ROUNDS] = [
    0x428a_2f98_d728_ae22,
    0x7137_4491_23ef_65cd,
    0xb5c0_fbcf_ec4d_3b2f,
    0xe9b5_dba5_8189_dbbc,
    0x3956_c25b_f348_b538,
    0x59f1_11f1_b605_d019,
    0x923f_82a4_af19_4f9b,
    0xab1c_5ed5_da6d_8118,
    0xd807_aa98_a303_0242,
    0x1283_5b01_4570_6fbe,
    0x2431_85be_4ee4_b28c,
    0x550c_7dc3_d5ff_b4e2,
    0x72be_5d74_f27b_896f,
    0x80de_b1fe_3b16_96b1,
    0x9bdc_06a7_25c7_1235,
    0xc19b_f174_cf69_2694,
    0xe49b_69c1_9ef1_4ad2,
    0xefbe_4786_384f_25e3,
    0x0fc1_9dc6_8b8c_d5b5,
    0x240c_a1cc_77ac_9c65,
    0x2de9_2c6f_592b_0275,
    0x4a74_84aa_6ea6_e483,
    0x5cb0_a9dc_bd41_fbd4,
    0x76f9_88da_8311_53b5,
    0x983e_5152_ee66_dfab,
    0xa831_c66d_2db4_3210,
    0xb003_27c8_98fb_213f,
    0xbf59_7fc7_beef_0ee4,
    0xc6e0_0bf3_3da8_8fc2,
    0xd5a7_9147_930a_a725,
    0x06ca_6351_e003_826f,
    0x1429_2967_0a0e_6e70,
    0x27b7_0a85_46d2_2ffc,
    0x2e1b_2138_5c26_c926,
    0x4d2c_6dfc_5ac4_2aed,
    0x5338_0d13_9d95_b3df,
    0x650a_7354_8baf_63de,
    0x766a_0abb_3c77_b2a8,
    0x81c2_c92e_47ed_aee6,
    0x9272_2c85_1482_353b,
    0xa2bf_e8a1_4cf1_0364,
    0xa81a_664b_bc42_3001,
    0xc24b_8b70_d0f8_9791,
    0xc76c_51a3_0654_be30,
    0xd192_e819_d6ef_5218,
    0xd699_0624_5565_a910,
    0xf40e_3585_5771_202a,
    0x106a_a070_32bb_d1b8,
    0x19a4_c116_b8d2_d0c8,
    0x1e37_6c08_5141_ab53,
    0x2748_774c_df8e_eb99,
    0x34b0_bcb5_e19b_48a8,
    0x391c_0cb3_c5c9_5a63,
    0x4ed8_aa4a_e341_8acb,
    0x5b9c_ca4f_7763_e373,
    0x682e_6ff3_d6b2_b8a3,
    0x748f_82ee_5def_b2fc,
    0x78a5_636f_4317_2f60,
    0x84c8_7814_a1f0_ab72,
    0x8cc7_0208_1a64_39ec,
    0x90be_fffa_2363_1e28,
    0xa450_6ceb_de82_bde9,
    0xbef9_a3f7_b2c6_7915,
    0xc671_78f2_e372_532b,
    0xca27_3ece_ea26_619c,
    0xd186_b8c7_21c0_c207,
    0xeada_7dd6_cde0_eb1e,
    0xf57d_4f7f_ee6e_d178,
    0x06f0_67aa_7217_6fba,
    0x0a63_7dc5_a2c8_98a6,
    0x113f_9804_bef9_0dae,
    0x1b71_0b35_131c_471b,
    0x28db_77f5_2304_7d84,
    0x32ca_ab7b_40c7_2493,
    0x3c9e_be0a_15c9_bebc,
    0x431d_67c4_9c10_0d4c,
    0x4cc5_d4be_cb3e_42b6,
    0x597f_299c_fc65_7e2a,
    0x5fcb_6fab_3ad6_faec,
    0x6c44_198c_4a47_5817,
];

pub const SHA384_IV: [u64; 8] = [
    0xcbbb_9d5d_c105_9ed8,
    0x629a_292a_367c_d507,
    0x9159_015a_3070_dd17,
    0x152f_ecd8_f70e_5939,
    0x6733_2667_ffc0_0b31,
    0x8eb4_4a87_6858_1511,
    0xdb0c_2e0d_64f9_8fa7,
    0x47b5_481d_befa_4fa4,
];

pub const SHA512_IV: [u64; 8] = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];

pub const SHA512_224_IV: [u64; 8] = [
    0x8c3d_37c8_1954_4da2,
    0x73e1_9966_89dc_d4d6,
    0x1dfa_b7ae_32ff_9c82,
    0x679d_d514_582f_9fcf,
    0x0f6d_2b69_7bd4_4da8,
    0x77e3_6f73_04c4_8942,
    0x3f9d_85a8_6a1d_36c8,
    0x1112_e6ad_91d6_92a1,
];

pub const SHA512_256_IV: [u64; 8] = [
    0x2231_2194_fc2b_f72c,
    0x9f55_5fa3_c84c_64c2,
    0x2393_b86b_6f53_b151,
    0x9638_7719_5940_eabd,
    0x9628_3ee2_a88e_ffe3,
    0xbe5e_1e25_5386_3992,
    0x2b01_99fc_2c85_b8aa,
    0x0eb7_2ddc_81c5_2ca2,
];

#[inline]
pub fn sha512_compress(state: &mut [u64; 8], blocks: &[[u8; SHA512_BLOCK_LEN]]) {
    compress(state, blocks.as_flattened());
    wipe_frames();
}

#[doc(hidden)]
#[inline]
pub fn sha512_compress_unwiped(state: &mut [u64; 8], blocks: &[[u8; SHA512_BLOCK_LEN]]) {
    compress(state, blocks.as_flattened());
}

#[inline]
pub fn sha512_compress_portable(state: &mut [u64; 8], blocks: &[[u8; SHA512_BLOCK_LEN]]) {
    compress_portable(state, blocks.as_flattened());
    wipe_portable_frames();
}

#[inline]
pub(crate) fn compress(state: &mut [u64; 8], data: &[u8]) {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::hw::aarch64::sha512_available() {
        crate::hw::aarch64::sha512_compress(state, data);
        return;
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    if crate::hw::wasm32::sha512_available() {
        crate::hw::wasm32::sha512_compress(state, data);
        return;
    }
    compress_portable(state, data);
}

#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    reason = "`C512.compress_portable_spec` proves every block in bounds"
)]
pub(crate) fn compress_portable(state: &mut [u64; 8], data: &[u8]) {
    assert!(
        data.len().is_multiple_of(SHA512_BLOCK_LEN),
        "the compression takes whole blocks"
    );
    let mut offset = 0;
    // Bound: `offset` grows by a block each iteration, up to the length of `data`.
    while offset < data.len() {
        compress_block(state, &data[offset..offset + SHA512_BLOCK_LEN]);
        offset += SHA512_BLOCK_LEN;
    }
}

#[inline]
fn ch(x: u64, y: u64, z: u64) -> u64 {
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
fn big_sigma0(x: u64) -> u64 {
    x.rotate_right(28) ^ x.rotate_right(34) ^ x.rotate_right(39)
}

#[inline]
fn big_sigma1(x: u64) -> u64 {
    x.rotate_right(14) ^ x.rotate_right(18) ^ x.rotate_right(41)
}

#[inline]
fn small_sigma0(x: u64) -> u64 {
    x.rotate_right(1) ^ x.rotate_right(8) ^ (x >> 7)
}

#[inline]
fn small_sigma1(x: u64) -> u64 {
    x.rotate_right(19) ^ x.rotate_right(61) ^ (x >> 6)
}

#[derive(Clone, Copy)]
pub(crate) struct Vars {
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    e: u64,
    f: u64,
    g: u64,
    h: u64,
    bc: u64,
}

impl Vars {
    #[inline]
    pub(crate) fn new(state: &[u64; 8]) -> Self {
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
    pub(crate) fn add_to(self, state: &mut [u64; 8]) {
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
pub(crate) fn round(v: Vars, kw: u64) -> Vars {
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
    reason = "`C512.word_spec` proves every index in bounds"
)]
#[expect(
    clippy::inline_always,
    reason = "inlined at a constant `t`, the slot indices fold and `w` stays in registers"
)]
#[inline(always)]
fn word(w: &mut [u64; 16], t: usize) -> u64 {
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
    reason = "`C512.step_spec` proves the round below `ROUNDS`, as at every call"
)]
#[expect(
    clippy::inline_always,
    reason = "inlined at a constant `t`, the slot indices fold and `w` stays in registers"
)]
#[inline(always)]
fn step(v: Vars, w: &mut [u64; 16], k: &[u64; ROUNDS], t: usize) -> Vars {
    round(v, k[t].wrapping_add(word(w, t)))
}

macro_rules! steps {
    ($v:ident, $w:ident, $k:ident; $($t:literal)*) => {
        $( $v = step($v, &mut $w, $k, $t); )*
    };
}

#[inline]
fn round_constants() -> &'static [u64; ROUNDS] {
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
fn compress_block(state: &mut [u64; 8], block: &[u8]) {
    let k = round_constants();
    let mut w = load_block(block);
    let mut v = Vars::new(state);
    #[rustfmt::skip]
    steps!(v, w, k;
        0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32
        33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62
        63 64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79
    );
    v.add_to(state);
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C512.load_block_spec` proves every index in bounds"
)]
#[inline]
fn load_block(block: &[u8]) -> [u64; 16] {
    let b = &block[..SHA512_BLOCK_LEN];
    let mut w = [0u64; 16];
    let mut i = 0;
    // Bound: one iteration for each of the 16 words.
    while i < 16 {
        w[i] = u64::from_be_bytes([
            b[8 * i],
            b[8 * i + 1],
            b[8 * i + 2],
            b[8 * i + 3],
            b[8 * i + 4],
            b[8 * i + 5],
            b[8 * i + 6],
            b[8 * i + 7],
        ]);
        i += 1;
    }
    w
}

#[derive(Clone)]
pub(crate) struct Engine {
    state: [u64; 8],
    buffer: [u8; SHA512_BLOCK_LEN],
    buffered: usize,
    blocks: u64,
}

impl Engine {
    pub(crate) const fn new(iv: [u64; 8], blocks: u64) -> Self {
        Self {
            state: iv,
            buffer: [0; SHA512_BLOCK_LEN],
            buffered: 0,
            blocks,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`C512.update_spec` proves every range in bounds"
    )]
    pub(crate) fn update(&mut self, data: &[u8]) {
        assert!(
            self.buffered < SHA512_BLOCK_LEN,
            "the buffer holds less than a block"
        );
        let mut data = data;
        if self.buffered > 0 {
            let take = min(SHA512_BLOCK_LEN - self.buffered, data.len());
            self.buffer[self.buffered..self.buffered + take].copy_from_slice(&data[..take]);
            self.buffered += take;
            data = &data[take..];
            if self.buffered < SHA512_BLOCK_LEN {
                return;
            }
            compress(&mut self.state, &self.buffer);
            self.blocks += 1;
            self.buffer = [0; SHA512_BLOCK_LEN];
            self.buffered = 0;
        }
        let whole = data.len() - data.len() % SHA512_BLOCK_LEN;
        if whole > 0 {
            compress(&mut self.state, &data[..whole]);
            self.blocks += (whole / SHA512_BLOCK_LEN) as u64;
        }
        let rest = &data[whole..];
        if !rest.is_empty() {
            self.buffer[..rest.len()].copy_from_slice(rest);
        }
        self.buffered = rest.len();
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`C512.finalize_spec` proves every index in bounds"
    )]
    pub(crate) fn finalize(&mut self) {
        let bits = (u128::from(self.blocks) * SHA512_BLOCK_LEN as u128 + self.buffered as u128) * 8;
        let end = SHA512_BLOCK_LEN - LENGTH_FIELD;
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
        wipe_words64(&mut self.state);
        wipe_bytes(&mut self.buffer);
    }
}

#[inline]
const fn min(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C512.digest_bytes_spec` proves every range in bounds for a digest of at most 64 bytes"
)]
#[inline]
fn digest_bytes<const N: usize>(state: &[u64; 8]) -> [u8; N] {
    let mut full = [0u8; 64];
    let mut i = 0;
    // Bound: one iteration for each of the 8 words.
    while i < 8 {
        full[8 * i..8 * i + 8].copy_from_slice(&state[i].to_be_bytes());
        i += 1;
    }
    let mut out = [0u8; N];
    out.copy_from_slice(&full[..N]);
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C512.finish_spec` proves every index in bounds"
)]
#[inline]
fn finish_second_block<const N: usize>(state: &[u64; 8], tail: &[u8; N]) -> [u8; N] {
    let end = SHA512_BLOCK_LEN - LENGTH_FIELD;
    assert!(N < end, "the tail and its padding fit one block");
    let mut last = [0u8; SHA512_BLOCK_LEN];
    last[..N].copy_from_slice(tail);
    last[N] = 0x80;
    let bits = (SHA512_BLOCK_LEN + N) as u128 * 8;
    last[end..].copy_from_slice(&bits.to_be_bytes());
    let mut hash = *state;
    compress(&mut hash, &last);
    let digest = digest_bytes::<N>(&hash);
    wipe_words64(&mut hash);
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
                "as [`sha512_compress`] leaves it: the rest of a message is then hashed as if ",
                "those blocks had come first."
            )]
            pub const fn from_state(state: [u64; 8], blocks: u64) -> Self {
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
            type State = [u64; 8];

            #[inline]
            fn first_block(block: &[u8]) -> Self::State {
                assert!(block.len() == SHA512_BLOCK_LEN, "one whole block");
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
                wipe_words64(state);
            }

            #[inline]
            fn keys_in_pairs() -> bool {
                pair_instructions()
            }

            #[inline]
            fn counter_pairs_available() -> bool {
                pair_available()
            }

            #[inline]
            fn first_block_pair(a: &[u8], b: &[u8]) -> (Self::State, Self::State) {
                let (mut state_a, mut state_b) = ($iv, $iv);
                compress_pair(&mut state_a, a, &mut state_b, b);
                (state_a, state_b)
            }

            #[inline]
            fn xor_counter_pairs(&self, data: &mut [u8]) {
                self.engine.xor_counter_pairs::<$len>(data);
            }

            #[inline]
            fn finish_tail(_inner: &Self, _outer: &Self::State, _out: &mut [u8]) -> bool {
                false
            }

            #[inline]
            fn hmac_chain(
                _inner: &Self,
                _outer: &Self::State,
                _u: &mut [u8],
                _t: &mut [u8],
                _count: u32,
            ) -> bool {
                false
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

hasher!(Sha512, SHA512_IV, SHA512_LEN, sha512, "SHA-512");

hasher!(Sha384, SHA384_IV, SHA384_LEN, sha384, "SHA-384");

hasher!(
    Sha512_256,
    SHA512_256_IV,
    SHA512_256_LEN,
    sha512_256,
    "SHA-512/256"
);

hasher!(
    Sha512_224,
    SHA512_224_IV,
    SHA512_224_LEN,
    sha512_224,
    "SHA-512/224"
);

#[inline]
fn pair_instructions() -> bool {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::hw::aarch64::sha512_available() {
        return true;
    }
    false
}

#[inline]
pub(crate) fn pair_available() -> bool {
    if pair_instructions() {
        return true;
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    if crate::hw::wasm32::sha512_available() {
        return true;
    }
    false
}

#[inline]
pub(crate) fn compress_pair(
    state_a: &mut [u64; 8],
    block_a: &[u8],
    state_b: &mut [u64; 8],
    block_b: &[u8],
) {
    assert!(
        block_a.len() == SHA512_BLOCK_LEN && block_b.len() == SHA512_BLOCK_LEN,
        "one whole block each"
    );
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::hw::aarch64::sha512_available() {
        crate::hw::aarch64::sha512_compress_pair(state_a, block_a, state_b, block_b);
        return;
    }
    compress(state_a, block_a);
    compress(state_b, block_b);
}

const COUNTER_LEN: usize = 4;

impl Engine {
    #[expect(
        clippy::indexing_slicing,
        reason = "`C512.counter_pairs_spec` proves every range in bounds"
    )]
    fn xor_counter_pairs<const N: usize>(&self, data: &mut [u8]) {
        let at = self.buffered;
        let end = at + COUNTER_LEN;
        let count = if end < SHA512_BLOCK_LEN - LENGTH_FIELD {
            1
        } else {
            2
        };
        let last = count * SHA512_BLOCK_LEN;
        let bits = (u128::from(self.blocks) * SHA512_BLOCK_LEN as u128 + end as u128) * 8;
        let mut a = [0u8; 2 * SHA512_BLOCK_LEN];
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
                wipe_words64(&mut state_a);
                break;
            }
            b[at..end].copy_from_slice(&(c + 1).to_be_bytes());
            let mut state_b = self.state;
            compress_pair(
                &mut state_a,
                &a[..SHA512_BLOCK_LEN],
                &mut state_b,
                &b[..SHA512_BLOCK_LEN],
            );
            if count == 2 {
                compress_pair(
                    &mut state_a,
                    &a[SHA512_BLOCK_LEN..],
                    &mut state_b,
                    &b[SHA512_BLOCK_LEN..],
                );
            }
            offset = xor_digest::<N>(data, offset, &state_a);
            offset = xor_digest::<N>(data, offset, &state_b);
            wipe_words64(&mut state_a);
            wipe_words64(&mut state_b);
            counter += 2;
        }
        wipe_bytes(&mut a);
        wipe_bytes(&mut b);
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`C512.xor_digest_spec` proves every index in bounds"
)]
#[inline]
fn xor_digest<const N: usize>(data: &mut [u8], offset: usize, state: &[u64; 8]) -> usize {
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
