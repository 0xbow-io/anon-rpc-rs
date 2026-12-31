use crate::portable::{BLOCK_LEN, CHUNK_LEN, Cv, Words};
use crate::simd::sse41;

pub(crate) fn hash_chunks(
    chunks: &[[u8; CHUNK_LEN]],
    key: &Cv,
    counter: u64,
    flags: u32,
    out: &mut [Cv],
) -> usize {
    let mut done = 0;
    if let Some(proof) = sse41::Detected::get() {
        let groups = chunks.as_chunks::<{ sse41::DEGREE }>().0;
        let outs = out.as_chunks_mut::<{ sse41::DEGREE }>().0;
        for (group, cvs) in groups.iter().zip(outs.iter_mut()) {
            let c = counter.wrapping_add(done as u64);
            let counters = core::array::from_fn(|j| c.wrapping_add(j as u64));
            *cvs = sse41::hash_chunks(proof, group.each_ref(), key, &counters, flags);
            done += sse41::DEGREE;
        }
    }
    done
}

pub(crate) fn hash_parents(children: &[Words], key: &Cv, flags: u32, out: &mut [Cv]) -> usize {
    let mut done = 0;
    if let Some(proof) = sse41::Detected::get() {
        let groups = children.as_chunks::<{ sse41::DEGREE }>().0;
        let outs = out.as_chunks_mut::<{ sse41::DEGREE }>().0;
        for (group, cvs) in groups.iter().zip(outs.iter_mut()) {
            *cvs = sse41::hash_parents(proof, group.each_ref(), key, flags);
            done += sse41::DEGREE;
        }
    }
    done
}

pub(crate) fn xof_blocks(
    cv: &Cv,
    block: &Words,
    counter: u64,
    block_len: u32,
    flags: u32,
    out: &mut [[u8; BLOCK_LEN]],
) -> usize {
    let mut done = 0;
    if let Some(proof) = sse41::Detected::get() {
        for group in out.as_chunks_mut::<{ sse41::DEGREE }>().0.iter_mut() {
            let c = counter.wrapping_add(done as u64);
            sse41::xof_blocks(proof, cv, block, c, block_len, flags, group);
            done += sse41::DEGREE;
        }
    }
    done
}
