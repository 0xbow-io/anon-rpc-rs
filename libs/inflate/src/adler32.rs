pub(crate) const MODULUS: u32 = 65521;
pub(crate) const RUN_BYTES: usize = 5552;
const LANES: usize = 4;
const LANES_U32: u32 = 4;
const _: () = assert!(LANES_U32 as usize == LANES);
const _: () = assert!(255 * (RUN_BYTES as u64) * (RUN_BYTES as u64 - 1) / 2 <= u32::MAX as u64);

pub(crate) fn adler32(check: u32, bytes: &[u8]) -> u32 {
    let mut check = check;
    let done = crate::arch::adler32(&mut check, bytes);
    assert!(done <= bytes.len(), "the kernel sums bytes it was given");
    portable(check, bytes.get(done..).unwrap_or_default())
}

pub(crate) fn portable(check: u32, bytes: &[u8]) -> u32 {
    let (mut low, mut high) = (u64::from(check & 0xffff), u64::from(check >> 16));
    for run in bytes.chunks(RUN_BYTES) {
        let (total, indexed) = run_sums(run);
        let count = u64::try_from(run.len()).unwrap_or(0);
        high = (high + count * (low + u64::from(total)) - u64::from(indexed)) % u64::from(MODULUS);
        low = (low + u64::from(total)) % u64::from(MODULUS);
    }
    assert!(low < u64::from(MODULUS), "the low sum is reduced");
    assert!(high < u64::from(MODULUS), "the high sum is reduced");
    u32::try_from(high << 16 | low).unwrap_or(0)
}

fn run_sums(run: &[u8]) -> (u32, u32) {
    assert!(run.len() <= RUN_BYTES, "a run fits the sums' bound");
    let mut lanes = [0u32; LANES];
    let mut prefixes = [0u32; LANES];
    let (groups, tail) = run.as_chunks::<LANES>();
    let count = u32::try_from(groups.len()).unwrap_or(0);
    for group in groups {
        for ((lane, prefix), &byte) in lanes.iter_mut().zip(&mut prefixes).zip(group) {
            *lane += u32::from(byte);
            *prefix += *lane;
        }
    }
    let (mut total, mut indexed) = (0u32, 0u32);
    for (offset, (lane, prefix)) in (0u32..).zip(lanes.iter().zip(&prefixes)) {
        total += lane;
        indexed += LANES_U32 * (count * lane - prefix) + offset * lane;
    }
    let first = count * LANES_U32;
    for (index, &byte) in (first..).zip(tail) {
        total += u32::from(byte);
        indexed += index * u32::from(byte);
    }
    (total, indexed)
}
