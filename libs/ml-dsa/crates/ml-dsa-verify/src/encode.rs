use crate::params::{N, Params, T1_POLY_BYTES};

const BITS_MAX: u32 = 20;

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `unpack_bits_spec` proves every index in range"
)]
pub(crate) fn unpack_bits(bytes: &[u8], bits: u32, out: &mut [i32; N]) {
    assert!(bits > 0 && bits <= BITS_MAX && bytes.len() == 32 * bits as usize);
    let mask = (1u64 << bits) - 1;
    let mut acc: u64 = 0;
    let mut held: u32 = 0;
    let mut next = 0;
    let mut i = 0;
    // Bound: `i` rises by one to N.
    while i < N {
        // Bound: each coefficient needs at most three more bytes, since bits <= 20.
        while held < bits {
            acc |= u64::from(bytes[next]) << held;
            next += 1;
            held += 8;
        }
        #[expect(clippy::cast_possible_truncation, reason = "masked to at most 20 bits")]
        {
            out[i] = (acc & mask) as i32;
        }
        acc >>= bits;
        held -= bits;
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `pack_bits_spec` proves every index in range"
)]
pub(crate) fn pack_bits(w: &[i32; N], bits: u32, out: &mut [u8]) {
    assert!(bits > 0 && bits <= BITS_MAX && out.len() == 32 * bits as usize);
    let mut acc: u64 = 0;
    let mut held: u32 = 0;
    let mut next = 0;
    let mut i = 0;
    // Bound: `i` rises by one to N.
    while i < N {
        acc |= u64::from(w[i].cast_unsigned()) << held;
        held += bits;
        // Bound: at most three bytes are full after each coefficient, since bits <= 20.
        while held >= 8 {
            out[next] = acc.to_le_bytes()[0];
            next += 1;
            acc >>= 8;
            held -= 8;
        }
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `unpack_t1_spec` proves every index in range"
)]
pub(crate) fn unpack_t1(t1_bytes: &[u8], i: usize, out: &mut [i32; N]) {
    unpack_bits(
        &t1_bytes[i * T1_POLY_BYTES..(i + 1) * T1_POLY_BYTES],
        10,
        out,
    );
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `unpack_z_spec` proves every index in range"
)]
pub(crate) fn unpack_z(p: &Params, z_bytes: &[u8], i: usize, out: &mut [i32; N]) {
    let len = p.z_poly_bytes();
    unpack_bits(&z_bytes[i * len..(i + 1) * len], p.z_bits(), out);
    let gamma1 = p.gamma1();
    let mut j = 0;
    // Bound: `j` rises by one to N.
    while j < N {
        out[j] = gamma1 - out[j];
        j += 1;
    }
}

pub(crate) fn hint_is_valid(p: &Params, y: &[u8]) -> bool {
    assert_eq!(y.len(), p.omega + p.k);
    match hint_counts_end(p, y) {
        Some(end) => zero_from(y, end, p.omega),
        None => false,
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `hint_counts_end_spec` proves every index in range"
)]
fn hint_counts_end(p: &Params, y: &[u8]) -> Option<usize> {
    let mut index = 0;
    let mut i = 0;
    // Bound: `i` rises by one to `p.k`, or the loop returns.
    while i < p.k {
        let count = usize::from(y[p.omega + i]);
        if count < index || count > p.omega || !increasing(y, index, count) {
            return None;
        }
        index = count;
        i += 1;
    }
    Some(index)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `zero_from_spec` proves every index in range"
)]
fn zero_from(y: &[u8], from: usize, end: usize) -> bool {
    let mut index = from;
    // Bound: `index` rises by one to `end`, or the loop returns.
    while index < end {
        if y[index] != 0 {
            return false;
        }
        index += 1;
    }
    true
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `increasing_spec` proves every index in range"
)]
fn increasing(y: &[u8], first: usize, end: usize) -> bool {
    let mut index = first + 1;
    // Bound: `index` rises by one to `end`, or the loop returns.
    while index < end {
        if y[index - 1] >= y[index] {
            return false;
        }
        index += 1;
    }
    true
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `hint_row_spec` proves every index in range"
)]
pub(crate) fn hint_row<'a>(p: &Params, y: &'a [u8], i: usize) -> &'a [u8] {
    let start = if i == 0 {
        0
    } else {
        usize::from(y[p.omega + i - 1])
    };
    let end = usize::from(y[p.omega + i]);
    &y[start..end]
}
