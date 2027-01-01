#![forbid(unsafe_code)]

use crate::portable::{
    self, BLOCK_LEN, CHUNK_LEN, Cv, PARENT, Words, block_bytes, compress_cv, compress_xof,
};

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
use crate::simd::neon;
#[cfg(target_arch = "x86_64")]
use crate::simd::x86;

pub(crate) fn hash_chunks(
    chunks: &[[u8; CHUNK_LEN]],
    key: &Cv,
    counter: u64,
    flags: u32,
    out: &mut [Cv],
) {
    assert!(
        out.len() >= chunks.len(),
        "one chaining value for each chunk"
    );
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    ))]
    let done = neon_chunks(chunks, key, counter, flags, out);
    #[cfg(target_arch = "x86_64")]
    let done = x86::hash_chunks(chunks, key, counter, flags, out);
    #[cfg(not(any(
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little"
        ),
        target_arch = "x86_64"
    )))]
    let done = 0;
    let rest = chunks.get(done..).unwrap_or_default();
    let out = out.get_mut(done..).unwrap_or_default();
    let mut chunk_counter = counter.wrapping_add(done as u64);
    for (chunk, cv) in rest.iter().zip(out.iter_mut()) {
        *cv = portable::chunk_cv(chunk, key, chunk_counter, flags);
        chunk_counter = chunk_counter.wrapping_add(1);
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
fn neon_chunks(
    chunks: &[[u8; CHUNK_LEN]],
    key: &Cv,
    counter: u64,
    flags: u32,
    out: &mut [Cv],
) -> usize {
    let (wide, _) = chunks.as_chunks::<{ neon::DEGREE_X2 }>();
    let wide_outs = out.as_chunks_mut::<{ neon::DEGREE_X2 }>().0;
    let mut c = counter;
    for (group, cvs) in wide.iter().zip(wide_outs.iter_mut()) {
        let counters = core::array::from_fn(|j| c.wrapping_add(j as u64));
        *cvs = neon::hash_chunks_x2(group.each_ref(), key, &counters, flags);
        c = c.wrapping_add(neon::DEGREE_X2 as u64);
    }
    let wide_done = wide.len() * neon::DEGREE_X2;
    let chunks = chunks.get(wide_done..).unwrap_or_default();
    let out = out.get_mut(wide_done..).unwrap_or_default();
    if chunks.len() > neon::DEGREE {
        let lane = |j: usize| chunks.get(j).or(chunks.first()).unwrap_or(&[0; CHUNK_LEN]);
        let counters = core::array::from_fn(|j| c.wrapping_add(j as u64));
        let cvs = neon::hash_chunks_x2(core::array::from_fn(lane), key, &counters, flags);
        for (slot, cv) in out.iter_mut().zip(cvs.iter()).take(chunks.len()) {
            *slot = *cv;
        }
        return wide_done + chunks.len();
    }
    let (groups, rest) = chunks.as_chunks::<{ neon::DEGREE }>();
    let outs = out.as_chunks_mut::<{ neon::DEGREE }>().0;
    for (group, cvs) in groups.iter().zip(outs.iter_mut()) {
        let counters = [c, c.wrapping_add(1), c.wrapping_add(2), c.wrapping_add(3)];
        *cvs = neon::hash_chunks(
            [&group[0], &group[1], &group[2], &group[3]],
            key,
            &counters,
            flags,
        );
        c = c.wrapping_add(neon::DEGREE as u64);
    }
    let done = groups.len() * neon::DEGREE;
    if rest.len() < NEON_PARTIAL_MIN {
        return wide_done + done;
    }
    let lane = |j: usize| rest.get(j).or(rest.first()).unwrap_or(&[0; CHUNK_LEN]);
    let counters = [c, c.wrapping_add(1), c.wrapping_add(2), c.wrapping_add(3)];
    let cvs = neon::hash_chunks([lane(0), lane(1), lane(2), lane(3)], key, &counters, flags);
    let tail = out.get_mut(done..).unwrap_or_default();
    for (slot, cv) in tail.iter_mut().zip(cvs.iter()).take(rest.len()) {
        *slot = *cv;
    }
    wide_done + done + rest.len()
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
const NEON_PARTIAL_MIN: usize = 3;

pub(crate) fn hash_parents(children: &[Words], key: &Cv, flags: u32, out: &mut [Cv]) {
    assert!(
        out.len() >= children.len(),
        "one chaining value for each parent"
    );
    let flags = flags | PARENT;
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    ))]
    let done = neon_parents(children, key, flags, out);
    #[cfg(target_arch = "x86_64")]
    let done = x86::hash_parents(children, key, flags, out);
    #[cfg(not(any(
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little"
        ),
        target_arch = "x86_64"
    )))]
    let done = 0;
    let rest = children.get(done..).unwrap_or_default();
    let out = out.get_mut(done..).unwrap_or_default();
    for (words, cv) in rest.iter().zip(out.iter_mut()) {
        *cv = compress_cv(key, words, 0, portable::BLOCK_LEN_U32, flags);
    }
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
fn neon_xof(
    cv: &Cv,
    block: &Words,
    counter: u64,
    block_len: u32,
    flags: u32,
    out: &mut [[u8; BLOCK_LEN]],
) -> usize {
    let (wide, rest) = out.as_chunks_mut::<{ neon::DEGREE_X2 }>();
    let mut c = counter;
    for group in wide.iter_mut() {
        neon::xof_blocks_x2(cv, block, c, block_len, flags, group);
        c = c.wrapping_add(neon::DEGREE_X2 as u64);
    }
    let wide_done = wide.len() * neon::DEGREE_X2;
    let groups = rest.as_chunks_mut::<{ neon::DEGREE }>().0;
    for group in groups.iter_mut() {
        neon::xof_blocks(cv, block, c, block_len, flags, group);
        c = c.wrapping_add(neon::DEGREE as u64);
    }
    wide_done + groups.len() * neon::DEGREE
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
fn neon_parents(children: &[Words], key: &Cv, flags: u32, out: &mut [Cv]) -> usize {
    let (wide, _) = children.as_chunks::<{ neon::DEGREE_X2 }>();
    let wide_outs = out.as_chunks_mut::<{ neon::DEGREE_X2 }>().0;
    for (group, cvs) in wide.iter().zip(wide_outs.iter_mut()) {
        *cvs = neon::hash_parents_x2(group.each_ref(), key, flags);
    }
    let wide_done = wide.len() * neon::DEGREE_X2;
    let children = children.get(wide_done..).unwrap_or_default();
    let out = out.get_mut(wide_done..).unwrap_or_default();
    let (groups, rest) = children.as_chunks::<{ neon::DEGREE }>();
    let outs = out.as_chunks_mut::<{ neon::DEGREE }>().0;
    for (group, cvs) in groups.iter().zip(outs.iter_mut()) {
        *cvs = neon::hash_parents([&group[0], &group[1], &group[2], &group[3]], key, flags);
    }
    let done = groups.len() * neon::DEGREE;
    if rest.len() < NEON_PARTIAL_MIN {
        return wide_done + done;
    }
    let lane = |j: usize| rest.get(j).or(rest.first()).unwrap_or(&[0; 16]);
    let cvs = neon::hash_parents([lane(0), lane(1), lane(2), lane(3)], key, flags);
    let tail = out.get_mut(done..).unwrap_or_default();
    for (slot, cv) in tail.iter_mut().zip(cvs.iter()).take(rest.len()) {
        *slot = *cv;
    }
    wide_done + done + rest.len()
}

pub(crate) fn xof_blocks(
    cv: &Cv,
    block: &Words,
    counter: u64,
    block_len: u32,
    flags: u32,
    out: &mut [[u8; BLOCK_LEN]],
) {
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    ))]
    let done = neon_xof(cv, block, counter, block_len, flags, out);
    #[cfg(target_arch = "x86_64")]
    let done = x86::xof_blocks(cv, block, counter, block_len, flags, out);
    #[cfg(not(any(
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            target_endian = "little"
        ),
        target_arch = "x86_64"
    )))]
    let done = 0;
    let mut c = counter.wrapping_add(done as u64);
    let rest = out.get_mut(done..).unwrap_or_default();
    for slot in rest.iter_mut() {
        block_bytes(&compress_xof(cv, block, c, block_len, flags), slot);
        c = c.wrapping_add(1);
    }
}
