const MODULUS: u32 = 65521;
const RUN_BYTES: usize = 5552;
const _: () = assert!(255 * (RUN_BYTES as u64) * (RUN_BYTES as u64 - 1) / 2 <= u32::MAX as u64);

pub(crate) fn adler32(check: u32, bytes: &[u8]) -> u32 {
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
    let (mut total, mut indexed) = (0u32, 0u32);
    for (index, &byte) in (0u32..).zip(run) {
        total += u32::from(byte);
        indexed += index * u32::from(byte);
    }
    (total, indexed)
}
