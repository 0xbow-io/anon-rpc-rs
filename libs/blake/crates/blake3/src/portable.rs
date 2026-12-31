#![forbid(unsafe_code)]

pub const OUT_LEN: usize = 32;
pub const KEY_LEN: usize = 32;
pub const BLOCK_LEN: usize = 64;
pub const CHUNK_LEN: usize = 1024;

pub(crate) const BLOCKS_PER_CHUNK: usize = CHUNK_LEN / BLOCK_LEN;
pub(crate) const BLOCK_LEN_U32: u32 = 64;

const _: () = assert!(
    BLOCK_LEN_U32 as usize == BLOCK_LEN,
    "the two block lengths agree"
);

pub(crate) const CHUNK_START: u32 = 1 << 0;
pub(crate) const CHUNK_END: u32 = 1 << 1;
pub(crate) const PARENT: u32 = 1 << 2;
pub(crate) const ROOT: u32 = 1 << 3;
pub(crate) const KEYED_HASH: u32 = 1 << 4;
pub(crate) const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
pub(crate) const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

pub(crate) type Cv = [u32; 8];
pub(crate) type Words = [u32; 16];

pub(crate) const IV: Cv = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

pub(crate) const ROUNDS: usize = 7;

const PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

pub(crate) const SCHEDULE: [[usize; 16]; ROUNDS] = schedule();

#[expect(
    clippy::indexing_slicing,
    reason = "this runs only at compile time, where an index out of range fails the build"
)]
const fn schedule() -> [[usize; 16]; ROUNDS] {
    let mut s = [[0usize; 16]; ROUNDS];
    let mut i = 0;
    // Bound: the 16 message words.
    while i < 16 {
        s[0][i] = i;
        i += 1;
    }
    let mut r = 1;
    // Bound: the 7 rounds.
    while r < ROUNDS {
        let mut i = 0;
        // Bound: the 16 message words.
        while i < 16 {
            s[r][i] = s[r - 1][PERMUTATION[i]];
            i += 1;
        }
        r += 1;
    }
    s
}

#[expect(
    clippy::indexing_slicing,
    reason = "this runs only at compile time, where an index out of range fails the build"
)]
const fn schedule_in_range() -> bool {
    let mut r = 0;
    // Bound: the 7 rounds.
    while r < ROUNDS {
        let mut i = 0;
        // Bound: the 16 message words.
        while i < 16 {
            if SCHEDULE[r][i] >= 16 {
                return false;
            }
            i += 1;
        }
        r += 1;
    }
    true
}

const _: () = assert!(
    schedule_in_range(),
    "every schedule entry names a message word"
);

macro_rules! g {
    ($v:ident, $a:literal, $b:literal, $c:literal, $d:literal, $x:expr, $y:expr) => {
        $v[$a] = $v[$a].wrapping_add($x).wrapping_add($v[$b]);
        $v[$d] = ($v[$d] ^ $v[$a]).rotate_right(16);
        $v[$c] = $v[$c].wrapping_add($v[$d]);
        $v[$b] = ($v[$b] ^ $v[$c]).rotate_right(12);
        $v[$a] = $v[$a].wrapping_add($y).wrapping_add($v[$b]);
        $v[$d] = ($v[$d] ^ $v[$a]).rotate_right(8);
        $v[$c] = $v[$c].wrapping_add($v[$d]);
        $v[$b] = ($v[$b] ^ $v[$c]).rotate_right(7);
    };
}

#[inline(always)]
#[expect(clippy::inline_always, reason = "the round is the compression's body")]
#[expect(
    clippy::indexing_slicing,
    reason = "every `s` entry is below 16, which the assertion on `SCHEDULE` checks"
)]
fn round(v: &mut Words, m: &Words, s: &[usize; 16]) {
    g!(v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
    g!(v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
    g!(v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
    g!(v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
    g!(v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
    g!(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
    g!(v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
    g!(v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
}

#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "each caller keeps the state in registers"
)]
fn rounds(cv: &Cv, m: &Words, counter: u64, block_len: u32, flags: u32) -> Words {
    let mut v = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        low32(counter),
        high32(counter),
        block_len,
        flags,
    ];
    round(&mut v, m, &SCHEDULE[0]);
    round(&mut v, m, &SCHEDULE[1]);
    round(&mut v, m, &SCHEDULE[2]);
    round(&mut v, m, &SCHEDULE[3]);
    round(&mut v, m, &SCHEDULE[4]);
    round(&mut v, m, &SCHEDULE[5]);
    round(&mut v, m, &SCHEDULE[6]);
    v
}

#[inline]
#[expect(clippy::cast_possible_truncation, reason = "the counter's low 32 bits")]
pub(crate) const fn low32(counter: u64) -> u32 {
    counter as u32
}

#[inline]
pub(crate) const fn high32(counter: u64) -> u32 {
    (counter >> 32) as u32
}

#[inline]
pub(crate) fn compress_cv(cv: &Cv, m: &Words, counter: u64, block_len: u32, flags: u32) -> Cv {
    let v = rounds(cv, m, counter, block_len, flags);
    [
        v[0] ^ v[8],
        v[1] ^ v[9],
        v[2] ^ v[10],
        v[3] ^ v[11],
        v[4] ^ v[12],
        v[5] ^ v[13],
        v[6] ^ v[14],
        v[7] ^ v[15],
    ]
}

#[inline]
pub(crate) fn compress_xof(cv: &Cv, m: &Words, counter: u64, block_len: u32, flags: u32) -> Words {
    let mut v = rounds(cv, m, counter, block_len, flags);
    let (low, high) = v.split_at_mut(8);
    for ((l, h), c) in low.iter_mut().zip(high.iter_mut()).zip(cv) {
        *l ^= *h;
        *h ^= *c;
    }
    v
}

#[inline]
pub(crate) fn words(block: &[u8; BLOCK_LEN]) -> Words {
    let mut m = [0u32; 16];
    for (word, bytes) in m.iter_mut().zip(block.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*bytes);
    }
    m
}

#[inline]
pub(crate) fn key_words(key: &[u8; KEY_LEN]) -> Cv {
    let mut k = [0u32; 8];
    for (word, bytes) in k.iter_mut().zip(key.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*bytes);
    }
    k
}

#[inline]
pub(crate) fn cv_bytes(cv: &Cv) -> [u8; OUT_LEN] {
    let mut out = [0u8; OUT_LEN];
    for (bytes, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(cv) {
        *bytes = word.to_le_bytes();
    }
    out
}

#[inline]
pub(crate) fn block_bytes(v: &Words, out: &mut [u8; BLOCK_LEN]) {
    for (bytes, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(v) {
        *bytes = word.to_le_bytes();
    }
}

#[inline]
pub(crate) fn parent_words(left: &Cv, right: &Cv) -> Words {
    [
        left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7], right[0], right[1],
        right[2], right[3], right[4], right[5], right[6], right[7],
    ]
}

#[inline]
pub(crate) fn chunk_cv(chunk: &[u8; CHUNK_LEN], key: &Cv, counter: u64, flags: u32) -> Cv {
    let mut cv = *key;
    let blocks = chunk.as_chunks::<BLOCK_LEN>().0;
    let last = BLOCKS_PER_CHUNK - 1;
    for (index, block) in blocks.iter().enumerate() {
        let mut block_flags = flags;
        if index == 0 {
            block_flags |= CHUNK_START;
        }
        if index == last {
            block_flags |= CHUNK_END;
        }
        cv = compress_cv(&cv, &words(block), counter, BLOCK_LEN_U32, block_flags);
    }
    cv
}
