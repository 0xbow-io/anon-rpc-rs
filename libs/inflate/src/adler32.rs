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
    let mut rest = bytes;
    // Bound: each pass takes up to `RUN_BYTES` bytes, and at least one, until none are left.
    while !rest.is_empty() {
        let (run, after) = rest.split_at(rest.len().min(RUN_BYTES));
        rest = after;
        let (total, indexed) = run_sums(run);
        let count = u64::try_from(run.len()).unwrap_or(0);
        high = (high + count * (low + u64::from(total)) - u64::from(indexed)) % u64::from(MODULUS);
        low = (low + u64::from(total)) % u64::from(MODULUS);
    }
    assert!(low < u64::from(MODULUS), "the low sum is reduced");
    assert!(high < u64::from(MODULUS), "the high sum is reduced");
    u32::try_from(high << 16 | low).unwrap_or(0)
}

#[expect(
    clippy::indexing_slicing,
    reason = "each index stays below the length of the array or chunks it reads, as its loop tests"
)]
fn run_sums(run: &[u8]) -> (u32, u32) {
    assert!(run.len() <= RUN_BYTES, "a run fits the sums' bound");
    let mut lanes = [0u32; LANES];
    let mut prefixes = [0u32; LANES];
    let (groups, tail) = run.as_chunks::<LANES>();
    let count = u32::try_from(groups.len()).unwrap_or(0);
    let mut at = 0;
    // Bound: `at` rises by one each pass up to the groups' count.
    while at < groups.len() {
        let group = groups[at];
        let mut lane = 0;
        // Bound: `lane` rises by one each pass up to the lanes.
        while lane < LANES {
            lanes[lane] += u32::from(group[lane]);
            prefixes[lane] += lanes[lane];
            lane += 1;
        }
        at += 1;
    }
    let (mut total, mut indexed) = (0u32, 0u32);
    let mut offset = 0u32;
    // Bound: `offset` rises by one each pass up to the lanes.
    while offset < LANES_U32 {
        let (lane, prefix) = (lanes[offset as usize], prefixes[offset as usize]);
        total += lane;
        indexed += LANES_U32 * (count * lane - prefix) + offset * lane;
        offset += 1;
    }
    let first = count * LANES_U32;
    let mut at = 0;
    // Bound: `at` rises by one each pass up to the tail's length, below the lanes.
    while at < tail.len() {
        let byte = u32::from(tail[at]);
        total += byte;
        indexed += (first + u32::try_from(at).unwrap_or(0)) * byte;
        at += 1;
    }
    (total, indexed)
}
