use core::arch::x86_64::{
    __m128i, _mm_add_epi32, _mm_loadu_si128, _mm_or_si128, _mm_set1_epi32, _mm_setr_epi8,
    _mm_setr_epi32, _mm_shuffle_epi8, _mm_slli_epi32, _mm_srli_epi32, _mm_storeu_si128,
    _mm_unpackhi_epi32, _mm_unpackhi_epi64, _mm_unpacklo_epi32, _mm_unpacklo_epi64, _mm_xor_si128,
};

use crate::portable::{
    BLOCK_LEN, BLOCK_LEN_U32, BLOCKS_PER_CHUNK, CHUNK_END, CHUNK_LEN, CHUNK_START, Cv, IV,
    SCHEDULE, Words, high32, low32,
};

pub(crate) const DEGREE: usize = 4;

type V = __m128i;

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn splat(word: u32) -> V {
    _mm_set1_epi32(i32::from_ne_bytes(word.to_ne_bytes()))
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn lanes(words: [u32; DEGREE]) -> V {
    let [a, b, c, d] = words.map(|w| i32::from_ne_bytes(w.to_ne_bytes()));
    _mm_setr_epi32(a, b, c, d)
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn add(a: V, b: V) -> V {
    _mm_add_epi32(a, b)
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn xor(a: V, b: V) -> V {
    _mm_xor_si128(a, b)
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn rot16(x: V) -> V {
    _mm_shuffle_epi8(
        x,
        _mm_setr_epi8(2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13),
    )
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn rot12(x: V) -> V {
    _mm_or_si128(_mm_srli_epi32::<12>(x), _mm_slli_epi32::<20>(x))
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn rot8(x: V) -> V {
    _mm_shuffle_epi8(
        x,
        _mm_setr_epi8(1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12),
    )
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn rot7(x: V) -> V {
    _mm_or_si128(_mm_srli_epi32::<7>(x), _mm_slli_epi32::<25>(x))
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
#[expect(unsafe_code, reason = "a vector load takes a raw pointer")]
fn load(bytes: &[u8; 16]) -> V {
    // SAFETY: `bytes` is a reference to the 16 initialized bytes that `_mm_loadu_si128` reads,
    // which needs no alignment.
    unsafe { _mm_loadu_si128(bytes.as_ptr().cast()) }
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
#[expect(unsafe_code, reason = "a vector store takes a raw pointer")]
fn store(out: &mut [u8; 16], v: V) {
    // SAFETY: `out` is an exclusive reference to the 16 bytes that `_mm_storeu_si128` writes,
    // which needs no alignment.
    unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), v) }
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
#[expect(unsafe_code, reason = "a vector load takes a raw pointer")]
fn load_words(words: &[u32; 4]) -> V {
    // SAFETY: `words` is a reference to the 16 initialized bytes that `_mm_loadu_si128` reads,
    // which needs no alignment.
    unsafe { _mm_loadu_si128(words.as_ptr().cast()) }
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
#[expect(unsafe_code, reason = "a vector store takes a raw pointer")]
fn store_words(out: &mut [u32; 4], v: V) {
    // SAFETY: `out` is an exclusive reference to the 16 bytes that `_mm_storeu_si128` writes,
    // which needs no alignment.
    unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), v) }
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn transpose(a: V, b: V, c: V, d: V) -> [V; 4] {
    let ab01 = _mm_unpacklo_epi32(a, b);
    let ab23 = _mm_unpackhi_epi32(a, b);
    let cd01 = _mm_unpacklo_epi32(c, d);
    let cd23 = _mm_unpackhi_epi32(c, d);
    [
        _mm_unpacklo_epi64(ab01, cd01),
        _mm_unpackhi_epi64(ab01, cd01),
        _mm_unpacklo_epi64(ab23, cd23),
        _mm_unpackhi_epi64(ab23, cd23),
    ]
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn initial(h: &[V; 8], counters: &[u64; DEGREE], block_len: u32, flags: u32) -> [V; 16] {
    [
        h[0],
        h[1],
        h[2],
        h[3],
        h[4],
        h[5],
        h[6],
        h[7],
        splat(IV[0]),
        splat(IV[1]),
        splat(IV[2]),
        splat(IV[3]),
        lanes(counters.map(low32)),
        lanes(counters.map(high32)),
        splat(block_len),
        splat(flags),
    ]
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn feed_forward(v: &[V; 16]) -> [V; 8] {
    [
        xor(v[0], v[8]),
        xor(v[1], v[9]),
        xor(v[2], v[10]),
        xor(v[3], v[11]),
        xor(v[4], v[12]),
        xor(v[5], v[13]),
        xor(v[6], v[14]),
        xor(v[7], v[15]),
    ]
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn load_rows(rows: [&[u8; BLOCK_LEN]; DEGREE]) -> [V; 16] {
    let mut m = [splat(0); 16];
    let quarters = rows.map(|row| row.as_chunks::<16>().0);
    for (quarter, out) in m.as_chunks_mut::<4>().0.iter_mut().enumerate() {
        let lane = |j: usize| {
            quarters
                .get(j)
                .and_then(|q| q.get(quarter))
                .map_or(splat(0), |b| load(b))
        };
        *out = transpose(lane(0), lane(1), lane(2), lane(3));
    }
    m
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn load_parents(children: [&Words; DEGREE]) -> [V; 16] {
    let mut m = [splat(0); 16];
    for (quarter, out) in m.as_chunks_mut::<4>().0.iter_mut().enumerate() {
        let lane = |j: usize| {
            children
                .get(j)
                .and_then(|words| words.as_chunks::<4>().0.get(quarter))
                .map_or(splat(0), |w| load_words(w))
        };
        *out = transpose(lane(0), lane(1), lane(2), lane(3));
    }
    m
}

#[inline]
#[target_feature(enable = "ssse3,sse4.1")]
fn store_cvs(h: &[V; 8]) -> [Cv; DEGREE] {
    let low = transpose(h[0], h[1], h[2], h[3]);
    let high = transpose(h[4], h[5], h[6], h[7]);
    let mut out = [[0u32; 8]; DEGREE];
    for ((cv, l), h) in out.iter_mut().zip(low).zip(high) {
        if let [left, right] = cv.as_chunks_mut::<4>().0 {
            store_words(left, l);
            store_words(right, h);
        }
    }
    out
}

#[target_feature(enable = "ssse3,sse4.1")]
fn hash_chunks_sse41(
    chunks: [&[u8; CHUNK_LEN]; DEGREE],
    key: &Cv,
    counters: &[u64; DEGREE],
    flags: u32,
) -> [Cv; DEGREE] {
    let mut h = key.map(|w| splat(w));
    let blocks = chunks.map(|chunk| chunk.as_chunks::<BLOCK_LEN>().0);
    let mut index = 0;
    // Bound: the 16 blocks of a chunk.
    while index < BLOCKS_PER_CHUNK {
        let lane = |j: usize| blocks.get(j).and_then(|b| b.get(index)).unwrap_or(&[0; 64]);
        let m = load_rows([lane(0), lane(1), lane(2), lane(3)]);
        let mut block_flags = flags;
        if index == 0 {
            block_flags |= CHUNK_START;
        }
        if index == BLOCKS_PER_CHUNK - 1 {
            block_flags |= CHUNK_END;
        }
        let mut v = initial(&h, counters, BLOCK_LEN_U32, block_flags);
        rounds4!(v, m);
        h = feed_forward(&v);
        index += 1;
    }
    store_cvs(&h)
}

#[target_feature(enable = "ssse3,sse4.1")]
fn hash_parents_sse41(children: [&Words; DEGREE], key: &Cv, flags: u32) -> [Cv; DEGREE] {
    let h = key.map(|w| splat(w));
    let m = load_parents(children);
    let mut v = initial(&h, &[0; DEGREE], BLOCK_LEN_U32, flags);
    rounds4!(v, m);
    store_cvs(&feed_forward(&v))
}

#[target_feature(enable = "ssse3,sse4.1")]
fn xof_blocks_sse41(
    cv: &Cv,
    block: &Words,
    counter: u64,
    block_len: u32,
    flags: u32,
    out: &mut [[u8; BLOCK_LEN]; DEGREE],
) {
    let h = cv.map(|w| splat(w));
    let m = block.map(|w| splat(w));
    let counters = core::array::from_fn(|j| counter.wrapping_add(j as u64));
    let mut v = initial(&h, &counters, block_len, flags);
    rounds4!(v, m);
    let (low, high) = v.split_at_mut(8);
    for ((l, hi), c) in low.iter_mut().zip(high.iter_mut()).zip(cv) {
        *l = xor(*l, *hi);
        *hi = xor(*hi, splat(*c));
    }
    for (quarter, group) in v.as_chunks::<4>().0.iter().enumerate() {
        let lanes = transpose(group[0], group[1], group[2], group[3]);
        for (block, lane) in out.iter_mut().zip(lanes) {
            if let Some(row) = block.as_chunks_mut::<16>().0.get_mut(quarter) {
                store(row, lane);
            }
        }
    }
}

#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn hash_chunks(
    _proof: Detected,
    chunks: [&[u8; CHUNK_LEN]; DEGREE],
    key: &Cv,
    counters: &[u64; DEGREE],
    flags: u32,
) -> [Cv; DEGREE] {
    // SAFETY: a `Detected` exists only once the CPU is known to have SSSE3 and SSE4.1.
    unsafe { hash_chunks_sse41(chunks, key, counters, flags) }
}

#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn hash_parents(
    _proof: Detected,
    children: [&Words; DEGREE],
    key: &Cv,
    flags: u32,
) -> [Cv; DEGREE] {
    // SAFETY: a `Detected` exists only once the CPU is known to have SSSE3 and SSE4.1.
    unsafe { hash_parents_sse41(children, key, flags) }
}

#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn xof_blocks(
    _proof: Detected,
    cv: &Cv,
    block: &Words,
    counter: u64,
    block_len: u32,
    flags: u32,
    out: &mut [[u8; BLOCK_LEN]; DEGREE],
) {
    // SAFETY: a `Detected` exists only once the CPU is known to have SSSE3 and SSE4.1.
    unsafe { xof_blocks_sse41(cv, block, counter, block_len, flags, out) }
}

#[derive(Clone, Copy)]
pub(crate) struct Detected(());

impl Detected {
    #[cfg(feature = "std")]
    pub(crate) fn get() -> Option<Self> {
        let found =
            std::is_x86_feature_detected!("ssse3") && std::is_x86_feature_detected!("sse4.1");
        found.then_some(Self(()))
    }

    #[cfg(not(feature = "std"))]
    pub(crate) fn get() -> Option<Self> {
        let found = cfg!(all(target_feature = "ssse3", target_feature = "sse4.1"));
        found.then_some(Self(()))
    }
}
