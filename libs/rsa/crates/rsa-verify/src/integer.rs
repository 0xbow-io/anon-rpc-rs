use ecc_field::MAX_PUBLIC_LIMBS;

pub(crate) const MAX_LIMBS: usize = MAX_PUBLIC_LIMBS;

pub const MAX_MODULUS_OCTETS: usize = 8 * MAX_LIMBS;

pub const MAX_MODULUS_BITS: usize = 64 * MAX_LIMBS;

const WORD_OCTETS: usize = 8;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `strip_leading_zeros_spec` proves every index in range"
)]
pub(crate) fn strip_leading_zeros(bytes: &[u8]) -> &[u8] {
    let mut start = 0;
    // Bound: `start` rises by one to `bytes.len()`.
    while start < bytes.len() && bytes[start] == 0 {
        start += 1;
    }
    &bytes[start..]
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `less_than_spec` proves every index in range"
)]
pub(crate) fn less_than(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return a.len() < b.len();
    }
    let mut i = 0;
    // Bound: `i` rises by one to `a.len()`.
    while i < a.len() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `os2ip_spec` proves every index in range"
)]
pub(crate) fn os2ip<const M: usize>(bytes: &[u8]) -> [u64; M] {
    assert!(bytes.len() <= WORD_OCTETS * M, "the integer fits M limbs");
    let mut out = [0u64; M];
    let mut i = 0;
    // Bound: `i` rises by one to `bytes.len()`, at most `8 M`.
    while i < bytes.len() {
        let octet = u64::from(bytes[bytes.len() - 1 - i]);
        out[i / WORD_OCTETS] |= octet << (8 * (i % WORD_OCTETS));
        i += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `i2osp_spec` proves every index in range"
)]
pub(crate) fn i2osp<const M: usize>(value: &[u64; M], out: &mut [u8]) -> bool {
    let len = out.len();
    let mut i = 0;
    // Bound: `i` rises by one to `len`.
    while i < len {
        out[len - 1 - i] = octet(value, i);
        i += 1;
    }
    let mut rest = len;
    // Bound: `rest` rises by one to `8 M`.
    while rest < WORD_OCTETS * M {
        if octet(value, rest) != 0 {
            return false;
        }
        rest += 1;
    }
    true
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `octet_spec` proves every index in range"
)]
fn octet<const M: usize>(value: &[u64; M], i: usize) -> u8 {
    if i >= WORD_OCTETS * M {
        return 0;
    }
    (value[i / WORD_OCTETS] >> (8 * (i % WORD_OCTETS))).to_le_bytes()[0]
}
