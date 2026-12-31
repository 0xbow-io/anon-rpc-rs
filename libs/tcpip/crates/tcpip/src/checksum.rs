pub const SUM_BYTES_MAX: usize = 1 << 20;

#[inline]
pub fn sum(data: &[u8], initial: u64) -> u64 {
    assert!(data.len() <= SUM_BYTES_MAX, "a sum covers one packet");
    let mut total = initial & 0xffff_ffff;
    let (words, rest) = data.as_chunks::<8>();
    // Bound: one pass per eight bytes, at most `SUM_BYTES_MAX / 8`.
    for word in words {
        total += halves(u64::from_be_bytes(*word));
    }
    if !rest.is_empty() {
        let mut bytes = [0u8; 8];
        if let Some(into) = bytes.get_mut(..rest.len()) {
            into.copy_from_slice(rest);
        }
        total += halves(u64::from_be_bytes(bytes));
    }
    fold32(total)
}

#[inline]
pub fn halves(value: u64) -> u64 {
    (value >> 32) + (value & 0xffff_ffff)
}

#[inline]
pub fn fold32(total: u64) -> u64 {
    let once = (total & 0xffff_ffff) + (total >> 32);
    (once & 0xffff_ffff) + (once >> 32)
}

#[inline]
pub fn fold(total: u64) -> u16 {
    let wide = fold32(total);
    let once = (wide & 0xffff) + (wide >> 16);
    let twice = (once & 0xffff) + (once >> 16);
    let thrice = (twice & 0xffff) + (twice >> 16);
    (thrice & 0xffff) as u16
}

#[inline]
pub fn finish(total: u64) -> u16 {
    !fold(total)
}

#[inline]
pub fn checksum(data: &[u8]) -> u16 {
    finish(sum(data, 0))
}

#[inline]
pub fn verifies(total: u64) -> bool {
    fold(total) == 0xffff
}
