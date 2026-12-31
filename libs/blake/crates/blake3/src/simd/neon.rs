use core::arch::aarch64::{
    uint32x4_t, vaddq_u32, vcreate_u8, vdupq_n_u32, veorq_u32, vld1q_u8, vld1q_u32, vqtbl1q_u8,
    vreinterpretq_u8_u32, vreinterpretq_u16_u32, vreinterpretq_u32_u8, vreinterpretq_u32_u16,
    vreinterpretq_u32_u64, vreinterpretq_u64_u32, vrev32q_u16, vshrq_n_u32, vsliq_n_u32, vst1q_u8,
    vst1q_u32, vtrn1q_u32, vtrn1q_u64, vtrn2q_u32, vtrn2q_u64,
};

use crate::portable::{
    BLOCK_LEN, BLOCK_LEN_U32, BLOCKS_PER_CHUNK, CHUNK_END, CHUNK_LEN, CHUNK_START, Cv, IV,
    SCHEDULE, Words, high32, low32,
};

pub(crate) const DEGREE: usize = 4;

type V = uint32x4_t;

#[inline]
#[target_feature(enable = "neon")]
fn add(a: V, b: V) -> V {
    vaddq_u32(a, b)
}

#[inline]
#[target_feature(enable = "neon")]
fn xor(a: V, b: V) -> V {
    veorq_u32(a, b)
}

#[inline]
#[target_feature(enable = "neon")]
fn rot16(x: V) -> V {
    vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(x)))
}

#[inline]
#[target_feature(enable = "neon")]
fn rot12(x: V) -> V {
    vsliq_n_u32::<20>(vshrq_n_u32::<12>(x), x)
}

#[inline]
#[target_feature(enable = "neon")]
fn rot8(x: V) -> V {
    let table = vcombine_u8_const(0x0407_0605_0003_0201, 0x0c0f_0e0d_080b_0a09);
    vreinterpretq_u32_u8(vqtbl1q_u8(vreinterpretq_u8_u32(x), table))
}

#[inline]
#[target_feature(enable = "neon")]
fn vcombine_u8_const(low: u64, high: u64) -> core::arch::aarch64::uint8x16_t {
    core::arch::aarch64::vcombine_u8(vcreate_u8(low), vcreate_u8(high))
}

#[inline]
#[target_feature(enable = "neon")]
fn rot7(x: V) -> V {
    vsliq_n_u32::<25>(vshrq_n_u32::<7>(x), x)
}

struct Counters {
    low: V,
    high: V,
}

impl Counters {
    #[inline]
    #[target_feature(enable = "neon")]
    fn new(counters: &[u64; DEGREE]) -> Self {
        let low = [
            low32(counters[0]),
            low32(counters[1]),
            low32(counters[2]),
            low32(counters[3]),
        ];
        let high = [
            high32(counters[0]),
            high32(counters[1]),
            high32(counters[2]),
            high32(counters[3]),
        ];
        Self {
            low: vector(&low),
            high: vector(&high),
        }
    }
}

#[inline]
#[target_feature(enable = "neon")]
fn initial(h: &[V; 8], counters: &Counters, block_len: u32, flags: u32) -> [V; 16] {
    [
        h[0],
        h[1],
        h[2],
        h[3],
        h[4],
        h[5],
        h[6],
        h[7],
        vdupq_n_u32(IV[0]),
        vdupq_n_u32(IV[1]),
        vdupq_n_u32(IV[2]),
        vdupq_n_u32(IV[3]),
        counters.low,
        counters.high,
        vdupq_n_u32(block_len),
        vdupq_n_u32(flags),
    ]
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(unsafe_code, reason = "a vector load takes a raw pointer")]
pub(crate) fn vector(words: &[u32; 4]) -> V {
    // SAFETY: `words` is a reference to the 16 initialized bytes that `vld1q_u32` reads, at the
    // alignment of `u32`.
    unsafe { vld1q_u32(words.as_ptr()) }
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(unsafe_code, reason = "a vector load takes a raw pointer")]
pub(crate) fn load(bytes: &[u8; 16]) -> V {
    // SAFETY: `bytes` is a reference to the 16 initialized bytes that `vld1q_u8` reads, which needs
    // no alignment.
    vreinterpretq_u32_u8(unsafe { vld1q_u8(bytes.as_ptr()) })
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(unsafe_code, reason = "a vector store takes a raw pointer")]
pub(crate) fn store_words(out: &mut [u32; 4], v: V) {
    // SAFETY: `out` is an exclusive reference to the 16 bytes that `vst1q_u32` writes, at the
    // alignment of `u32`.
    unsafe { vst1q_u32(out.as_mut_ptr(), v) }
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(unsafe_code, reason = "a vector store takes a raw pointer")]
pub(crate) fn store_bytes(out: &mut [u8; 16], v: V) {
    let bytes = vreinterpretq_u8_u32(v);
    // SAFETY: `out` is an exclusive reference to the 16 bytes that `vst1q_u8` writes, which needs
    // no alignment.
    unsafe { vst1q_u8(out.as_mut_ptr(), bytes) }
}

#[inline]
#[target_feature(enable = "neon")]
fn transpose(a: V, b: V, c: V, d: V) -> [V; 4] {
    let ab0 = vtrn1q_u32(a, b);
    let ab1 = vtrn2q_u32(a, b);
    let cd0 = vtrn1q_u32(c, d);
    let cd1 = vtrn2q_u32(c, d);
    let wide = |half: V| vreinterpretq_u64_u32(half);
    [
        vreinterpretq_u32_u64(vtrn1q_u64(wide(ab0), wide(cd0))),
        vreinterpretq_u32_u64(vtrn1q_u64(wide(ab1), wide(cd1))),
        vreinterpretq_u32_u64(vtrn2q_u64(wide(ab0), wide(cd0))),
        vreinterpretq_u32_u64(vtrn2q_u64(wide(ab1), wide(cd1))),
    ]
}

#[inline]
#[target_feature(enable = "neon")]
fn load_blocks(blocks: [&[u8; BLOCK_LEN]; DEGREE]) -> [V; 16] {
    let mut m = [vdupq_n_u32(0); 16];
    let rows = blocks.map(|block| block.as_chunks::<16>().0);
    for (quarter, out) in m.as_chunks_mut::<4>().0.iter_mut().enumerate() {
        let lane = |j: usize| {
            rows.get(j)
                .and_then(|row| row.get(quarter))
                .map_or(vdupq_n_u32(0), |b| load(b))
        };
        *out = transpose(lane(0), lane(1), lane(2), lane(3));
    }
    m
}

#[inline]
#[target_feature(enable = "neon")]
fn load_parents(children: [&Words; DEGREE]) -> [V; 16] {
    let mut m = [vdupq_n_u32(0); 16];
    for (quarter, out) in m.as_chunks_mut::<4>().0.iter_mut().enumerate() {
        let lane = |j: usize| {
            children
                .get(j)
                .and_then(|words| words.as_chunks::<4>().0.get(quarter))
                .map_or(vdupq_n_u32(0), |w| vector(w))
        };
        *out = transpose(lane(0), lane(1), lane(2), lane(3));
    }
    m
}

#[inline]
#[target_feature(enable = "neon")]
fn store_cvs(h: &[V; 8]) -> [Cv; DEGREE] {
    let low = transpose(h[0], h[1], h[2], h[3]);
    let high = transpose(h[4], h[5], h[6], h[7]);
    let mut out = [[0u32; 8]; DEGREE];
    for ((cv, l), h) in out.iter_mut().zip(low).zip(high) {
        let halves = cv.as_chunks_mut::<4>().0;
        if let [left, right] = halves {
            store_words(left, l);
            store_words(right, h);
        }
    }
    out
}

#[target_feature(enable = "neon")]
fn hash_chunks_neon(
    chunks: [&[u8; CHUNK_LEN]; DEGREE],
    key: &Cv,
    counters: &[u64; DEGREE],
    flags: u32,
) -> [Cv; DEGREE] {
    let mut h = key.map(|w| vdupq_n_u32(w));
    let counters = Counters::new(counters);
    let blocks = chunks.map(|chunk| chunk.as_chunks::<BLOCK_LEN>().0);
    let mut index = 0;
    // Bound: the 16 blocks of a chunk.
    while index < BLOCKS_PER_CHUNK {
        let lane = |j: usize| blocks.get(j).and_then(|b| b.get(index)).unwrap_or(&[0; 64]);
        let m = load_blocks([lane(0), lane(1), lane(2), lane(3)]);
        let mut block_flags = flags;
        if index == 0 {
            block_flags |= CHUNK_START;
        }
        if index == BLOCKS_PER_CHUNK - 1 {
            block_flags |= CHUNK_END;
        }
        let mut v = initial(&h, &counters, BLOCK_LEN_U32, block_flags);
        rounds4!(v, m);
        h = feed_forward(&v);
        index += 1;
    }
    store_cvs(&h)
}

#[inline]
#[target_feature(enable = "neon")]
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

#[target_feature(enable = "neon")]
fn hash_parents_neon(children: [&Words; DEGREE], key: &Cv, flags: u32) -> [Cv; DEGREE] {
    let h = key.map(|w| vdupq_n_u32(w));
    let m = load_parents(children);
    let counters = Counters::new(&[0; DEGREE]);
    let mut v = initial(&h, &counters, BLOCK_LEN_U32, flags);
    rounds4!(v, m);
    store_cvs(&feed_forward(&v))
}

#[inline]
#[target_feature(enable = "neon")]
fn xof_counters(counter: u64) -> Counters {
    Counters::new(&[
        counter,
        counter.wrapping_add(1),
        counter.wrapping_add(2),
        counter.wrapping_add(3),
    ])
}

#[inline]
#[target_feature(enable = "neon")]
fn xof_store(v: &mut [V; 16], cv: &Cv, out: &mut [[u8; BLOCK_LEN]; DEGREE]) {
    let (low, high) = v.split_at_mut(8);
    for ((l, hi), c) in low.iter_mut().zip(high.iter_mut()).zip(cv) {
        *l = xor(*l, *hi);
        *hi = xor(*hi, vdupq_n_u32(*c));
    }
    for (quarter, group) in v.as_chunks::<4>().0.iter().enumerate() {
        let lanes = transpose(group[0], group[1], group[2], group[3]);
        for (block, lane) in out.iter_mut().zip(lanes) {
            if let Some(row) = block.as_chunks_mut::<16>().0.get_mut(quarter) {
                store_bytes(row, lane);
            }
        }
    }
}

#[target_feature(enable = "neon")]
fn xof_blocks_neon(
    cv: &Cv,
    block: &Words,
    counter: u64,
    block_len: u32,
    flags: u32,
    out: &mut [[u8; BLOCK_LEN]; DEGREE],
) {
    let h = cv.map(|w| vdupq_n_u32(w));
    let m = block.map(|w| vdupq_n_u32(w));
    let mut v = initial(&h, &xof_counters(counter), block_len, flags);
    rounds4!(v, m);
    xof_store(&mut v, cv, out);
}

#[target_feature(enable = "neon")]
fn xof_blocks_x2_neon(
    cv: &Cv,
    block: &Words,
    counter: u64,
    block_len: u32,
    flags: u32,
    out: &mut [[u8; BLOCK_LEN]; DEGREE_X2],
) {
    let h = cv.map(|w| vdupq_n_u32(w));
    let m = block.map(|w| vdupq_n_u32(w));
    let mut va = initial(&h, &xof_counters(counter), block_len, flags);
    let mut vb = initial(&h, &xof_counters(counter.wrapping_add(4)), block_len, flags);
    rounds8!(va, m, vb, m);
    let (first, second) = out.split_at_mut(DEGREE);
    if let (Ok(first), Ok(second)) = (
        <&mut [[u8; BLOCK_LEN]; DEGREE]>::try_from(first),
        <&mut [[u8; BLOCK_LEN]; DEGREE]>::try_from(second),
    ) {
        xof_store(&mut va, cv, first);
        xof_store(&mut vb, cv, second);
    }
}

#[target_feature(enable = "neon")]
fn hash_parents_x2_neon(children: [&Words; DEGREE_X2], key: &Cv, flags: u32) -> [Cv; DEGREE_X2] {
    let h = key.map(|w| vdupq_n_u32(w));
    let [c0, c1, c2, c3, c4, c5, c6, c7] = children;
    let ma = load_parents([c0, c1, c2, c3]);
    let mb = load_parents([c4, c5, c6, c7]);
    let counters = Counters::new(&[0; DEGREE]);
    let mut va = initial(&h, &counters, BLOCK_LEN_U32, flags);
    let mut vb = va;
    rounds8!(va, ma, vb, mb);
    let [a0, a1, a2, a3] = store_cvs(&feed_forward(&va));
    let [b0, b1, b2, b3] = store_cvs(&feed_forward(&vb));
    [a0, a1, a2, a3, b0, b1, b2, b3]
}

#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn xof_blocks_x2(
    cv: &Cv,
    block: &Words,
    counter: u64,
    block_len: u32,
    flags: u32,
    out: &mut [[u8; BLOCK_LEN]; DEGREE_X2],
) {
    // SAFETY: as in `hash_chunks`.
    unsafe { xof_blocks_x2_neon(cv, block, counter, block_len, flags, out) }
}

#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn hash_parents_x2(
    children: [&Words; DEGREE_X2],
    key: &Cv,
    flags: u32,
) -> [Cv; DEGREE_X2] {
    // SAFETY: as in `hash_chunks`.
    unsafe { hash_parents_x2_neon(children, key, flags) }
}

#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn hash_chunks(
    chunks: [&[u8; CHUNK_LEN]; DEGREE],
    key: &Cv,
    counters: &[u64; DEGREE],
    flags: u32,
) -> [Cv; DEGREE] {
    // SAFETY: `neon` is in the build (the `cfg` on `mod neon`), so the CPU has it.
    unsafe { hash_chunks_neon(chunks, key, counters, flags) }
}

#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn hash_parents(children: [&Words; DEGREE], key: &Cv, flags: u32) -> [Cv; DEGREE] {
    // SAFETY: as in `hash_chunks`.
    unsafe { hash_parents_neon(children, key, flags) }
}

#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn xof_blocks(
    cv: &Cv,
    block: &Words,
    counter: u64,
    block_len: u32,
    flags: u32,
    out: &mut [[u8; BLOCK_LEN]; DEGREE],
) {
    // SAFETY: as in `hash_chunks`.
    unsafe { xof_blocks_neon(cv, block, counter, block_len, flags, out) }
}

pub(crate) const DEGREE_X2: usize = 2 * DEGREE;

#[target_feature(enable = "neon")]
fn hash_chunks_x2_neon(
    chunks: [&[u8; CHUNK_LEN]; DEGREE_X2],
    key: &Cv,
    counters: &[u64; DEGREE_X2],
    flags: u32,
) -> [Cv; DEGREE_X2] {
    let mut ha = key.map(|w| vdupq_n_u32(w));
    let mut hb = ha;
    let ca = Counters::new(&[counters[0], counters[1], counters[2], counters[3]]);
    let cb = Counters::new(&[counters[4], counters[5], counters[6], counters[7]]);
    let blocks = chunks.map(|chunk| chunk.as_chunks::<BLOCK_LEN>().0);
    let mut index = 0;
    // Bound: the 16 blocks of a chunk.
    while index < BLOCKS_PER_CHUNK {
        let lane = |j: usize| blocks.get(j).and_then(|b| b.get(index)).unwrap_or(&[0; 64]);
        let ma = load_blocks([lane(0), lane(1), lane(2), lane(3)]);
        let mb = load_blocks([lane(4), lane(5), lane(6), lane(7)]);
        let mut block_flags = flags;
        if index == 0 {
            block_flags |= CHUNK_START;
        }
        if index == BLOCKS_PER_CHUNK - 1 {
            block_flags |= CHUNK_END;
        }
        let mut va = initial(&ha, &ca, BLOCK_LEN_U32, block_flags);
        let mut vb = initial(&hb, &cb, BLOCK_LEN_U32, block_flags);
        rounds8!(va, ma, vb, mb);
        ha = feed_forward(&va);
        hb = feed_forward(&vb);
        index += 1;
    }
    let [a0, a1, a2, a3] = store_cvs(&ha);
    let [b0, b1, b2, b3] = store_cvs(&hb);
    [a0, a1, a2, a3, b0, b1, b2, b3]
}

#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn hash_chunks_x2(
    chunks: [&[u8; CHUNK_LEN]; DEGREE_X2],
    key: &Cv,
    counters: &[u64; DEGREE_X2],
    flags: u32,
) -> [Cv; DEGREE_X2] {
    // SAFETY: as in `hash_chunks`.
    unsafe { hash_chunks_x2_neon(chunks, key, counters, flags) }
}
