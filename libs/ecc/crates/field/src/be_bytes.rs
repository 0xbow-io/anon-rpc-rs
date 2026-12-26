#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `be_word_spec` proves every index in range"
)]
const fn be_word(bytes: &[u8], at: usize) -> u64 {
    u64::from_be_bytes([
        bytes[at],
        bytes[at + 1],
        bytes[at + 2],
        bytes[at + 3],
        bytes[at + 4],
        bytes[at + 5],
        bytes[at + 6],
        bytes[at + 7],
    ])
}

#[inline]
#[must_use]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `limbs_from_be_bytes_spec` proves every index in range"
)]
pub const fn limbs_from_be_bytes<const N: usize>(bytes: &[u8]) -> [u64; N] {
    assert!(bytes.len() == 8 * N, "a limb takes 8 bytes");
    let mut value = [0u64; N];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        value[N - 1 - i] = be_word(bytes, 8 * i);
        i += 1;
    }
    value
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `limbs_to_be_bytes_spec` proves every index in range"
)]
pub const fn limbs_to_be_bytes<const N: usize>(value: &[u64; N], out: &mut [u8]) {
    assert!(out.len() == 8 * N, "a limb takes 8 bytes");
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        let word = value[N - 1 - i].to_be_bytes();
        let at = 8 * i;
        out[at] = word[0];
        out[at + 1] = word[1];
        out[at + 2] = word[2];
        out[at + 3] = word[3];
        out[at + 4] = word[4];
        out[at + 5] = word[5];
        out[at + 6] = word[6];
        out[at + 7] = word[7];
        i += 1;
    }
}
