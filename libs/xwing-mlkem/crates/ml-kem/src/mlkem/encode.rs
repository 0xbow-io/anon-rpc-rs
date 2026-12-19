use ct_wipe::Wipe;

use super::poly::{N, Poly, Q, to_unsigned};

pub(crate) const POLY_BYTES: usize = 384;
pub(crate) const POLY_BYTES_10: usize = 320;
pub(crate) const POLY_BYTES_11: usize = 352;
pub(crate) const POLY_BYTES_4: usize = 128;
pub(crate) const POLY_BYTES_5: usize = 160;

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `put_spec` proves every index in range"
)]
fn put<const B: usize, const L: usize>(out: &mut [u8; L], at: usize, word: u64) {
    let bytes = word.to_le_bytes();
    let mut j = 0;
    // Bound: `j` rises by one each pass to the constant `B`.
    while j < B {
        out[at + j] = bytes[j];
        j += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `put_wide_spec` proves every index in range"
)]
fn put_wide<const B: usize, const L: usize>(out: &mut [u8; L], at: usize, word: u128) {
    let bytes = word.to_le_bytes();
    let mut j = 0;
    // Bound: `j` rises by one each pass to the constant `B`.
    while j < B {
        out[at + j] = bytes[j];
        j += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `get_spec` proves every index in range"
)]
fn get<const B: usize, const L: usize>(bytes: &[u8; L], at: usize) -> u64 {
    let mut w = [0u8; 8];
    let mut j = 0;
    // Bound: `j` rises by one each pass to the constant `B`.
    while j < B {
        w[j] = bytes[at + j];
        j += 1;
    }
    u64::from_le_bytes(w)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `get_wide_spec` proves every index in range"
)]
fn get_wide<const B: usize, const L: usize>(bytes: &[u8; L], at: usize) -> u128 {
    let mut w = [0u8; 16];
    let mut j = 0;
    // Bound: `j` rises by one each pass to the constant `B`.
    while j < B {
        w[j] = bytes[at + j];
        j += 1;
    }
    u128::from_le_bytes(w)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `encode12_at_spec` proves every index in range"
)]
pub(crate) fn encode12_at<const L: usize>(p: &Poly, out: &mut [u8; L], offset: usize) {
    assert!(offset <= L && L - offset >= POLY_BYTES);
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N / 2`.
    while i < N / 2 {
        let t0 = to_unsigned(p.0[2 * i]);
        let t1 = to_unsigned(p.0[2 * i + 1]);
        out[offset + 3 * i] = t0.to_le_bytes()[0];
        out[offset + 3 * i + 1] = ((t0 >> 8) | (t1 << 4)).to_le_bytes()[0];
        out[offset + 3 * i + 2] = (t1 >> 4).to_le_bytes()[0];
        i += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode12_at_spec` proves every index in range"
)]
pub(crate) fn decode12_at<const L: usize>(bytes: &[u8; L], offset: usize) -> Poly {
    assert!(offset <= L && L - offset >= POLY_BYTES);
    let mut p = Poly::ZERO;
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N / 2`.
    while i < N / 2 {
        let (b0, b1, b2) = (
            u16::from(bytes[offset + 3 * i]),
            u16::from(bytes[offset + 3 * i + 1]),
            u16::from(bytes[offset + 3 * i + 2]),
        );
        p.0[2 * i] = (b0 | ((b1 & 0x0f) << 8)).cast_signed();
        p.0[2 * i + 1] = ((b1 >> 4) | (b2 << 4)).cast_signed();
        i += 1;
    }
    p
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `is_reduced12_spec` proves every index in range"
)]
pub(crate) fn is_reduced12<const L: usize>(bytes: &[u8; L], len: usize) -> bool {
    assert!(len <= L && len.is_multiple_of(3));
    let mut reduced = true;
    let mut i = 0;
    // Bound: `i` rises by one each pass to the `len / 3` triples of the encoded vector.
    while i < len / 3 {
        let (b0, b1, b2) = (
            u16::from(bytes[3 * i]),
            u16::from(bytes[3 * i + 1]),
            u16::from(bytes[3 * i + 2]),
        );
        let d1 = b0 | ((b1 & 0x0f) << 8);
        let d2 = (b1 >> 4) | (b2 << 4);
        reduced &= (d1 < Q.cast_unsigned()) & (d2 < Q.cast_unsigned());
        i += 1;
    }
    reduced
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `compress10_spec` proves every index in range"
)]
pub(crate) fn compress10(p: &Poly, out: &mut [u8; POLY_BYTES_10]) {
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 4`.
    while group < N / 4 {
        let mut w = 0u64;
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `4`.
        while i < 4 {
            let t = compress10_value(u32::from(to_unsigned(p.0[4 * group + i])));
            w |= u64::from(t) << (10 * i);
            i += 1;
        }
        put::<5, _>(out, 5 * group, w);
        group += 1;
    }
}

#[inline]
const fn compress10_value(x: u32) -> u32 {
    ((x * 161_271 + 261_911) >> 19) & 0x3ff
}

pub(crate) fn decompress10(bytes: &[u8; POLY_BYTES_10]) -> Poly {
    if cfg!(target_arch = "aarch64") {
        decompress10_split(bytes)
    } else {
        decompress10_fused(bytes)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decompress10_split_spec` proves every index in range"
)]
pub(crate) fn decompress10_split(bytes: &[u8; POLY_BYTES_10]) -> Poly {
    let mut values = [0u32; N];
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 4`.
    while group < N / 4 {
        let w = get::<5, _>(bytes, 5 * group);
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `4`.
        while i < 4 {
            values[4 * group + i] = u32::from(narrow((w >> (10 * i)) & 0x3ff).cast_unsigned());
            i += 1;
        }
        group += 1;
    }
    let mut p = Poly::ZERO;
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N`.
    while i < N {
        p.0[i] = narrow(u64::from((values[i] * 3329 + 512) >> 10));
        i += 1;
    }
    p
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decompress10_fused_spec` proves every index in range"
)]
pub(crate) fn decompress10_fused(bytes: &[u8; POLY_BYTES_10]) -> Poly {
    let mut p = Poly::ZERO;
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 4`.
    while group < N / 4 {
        let w = get::<5, _>(bytes, 5 * group);
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `4`.
        while i < 4 {
            let y = (w >> (10 * i)) & 0x3ff;
            p.0[4 * group + i] = narrow((y * 3329 + 512) >> 10);
            i += 1;
        }
        group += 1;
    }
    p
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `compress11_spec` proves every index in range"
)]
pub(crate) fn compress11(p: &Poly, out: &mut [u8; POLY_BYTES_11]) {
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 8`.
    while group < N / 8 {
        let mut w = 0u128;
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `8`.
        while i < 8 {
            w |= u128::from(compress_value::<11>(to_unsigned(p.0[8 * group + i]))) << (11 * i);
            i += 1;
        }
        put_wide::<11, _>(out, 11 * group, w);
        group += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decompress11_spec` proves every index in range"
)]
pub(crate) fn decompress11(bytes: &[u8; POLY_BYTES_11]) -> Poly {
    let mut p = Poly::ZERO;
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 8`.
    while group < N / 8 {
        let w = get_wide::<11, _>(bytes, 11 * group);
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `8`.
        while i < 8 {
            let y = narrow_wide((w >> (11 * i)) & 0x7ff);
            p.0[8 * group + i] = narrow((y * 3329 + 1024) >> 11);
            i += 1;
        }
        group += 1;
    }
    p
}

#[inline]
const fn compress_value<const D: u32>(x: u16) -> u64 {
    (((((x as u64) << D) + 1664) * 10_321_340) >> 35) & ((1 << D) - 1)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `compress5_spec` proves every index in range"
)]
pub(crate) fn compress5(p: &Poly, out: &mut [u8; POLY_BYTES_5]) {
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 8`.
    while group < N / 8 {
        let mut w = 0u64;
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `8`.
        while i < 8 {
            w |= compress_value::<5>(to_unsigned(p.0[8 * group + i])) << (5 * i);
            i += 1;
        }
        put::<5, _>(out, 5 * group, w);
        group += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decompress5_spec` proves every index in range"
)]
pub(crate) fn decompress5(bytes: &[u8; POLY_BYTES_5]) -> Poly {
    let mut p = Poly::ZERO;
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 8`.
    while group < N / 8 {
        let w = get::<5, _>(bytes, 5 * group);
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `8`.
        while i < 8 {
            let y = (w >> (5 * i)) & 0x1f;
            p.0[8 * group + i] = narrow((y * 3329 + 16) >> 5);
            i += 1;
        }
        group += 1;
    }
    p
}

#[inline]
const fn compress4_value(x: u16) -> u64 {
    (((((x as u64) << 4) + 1665) * 80635) >> 28) & 0xf
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `compress4_spec` proves every index in range"
)]
pub(crate) fn compress4(p: &Poly, out: &mut [u8; POLY_BYTES_4]) {
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N / 2`.
    while i < N / 2 {
        let t0 = compress4_value(to_unsigned(p.0[2 * i]));
        let t1 = compress4_value(to_unsigned(p.0[2 * i + 1]));
        out[i] = (t0 | (t1 << 4)).to_le_bytes()[0];
        i += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decompress4_spec` proves every index in range"
)]
pub(crate) fn decompress4(bytes: &[u8; POLY_BYTES_4]) -> Poly {
    let mut p = Poly::ZERO;
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N / 2`.
    while i < N / 2 {
        let b = u64::from(bytes[i]);
        p.0[2 * i] = narrow(((b & 0xf) * 3329 + 8) >> 4);
        p.0[2 * i + 1] = narrow(((b >> 4) * 3329 + 8) >> 4);
        i += 1;
    }
    p
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `compress1_spec` proves every index in range"
)]
pub(crate) fn compress1(p: &Poly, out: &mut [u8; 32]) {
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 8`.
    while group < N / 8 {
        let mut byte = 0u32;
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `8`.
        while i < 8 {
            let x = u32::from(to_unsigned(p.0[8 * group + i]));
            byte |= (((((x << 1) + 1665) * 80635) >> 28) & 1) << i;
            i += 1;
        }
        out[group] = byte.to_le_bytes()[0];
        group += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decompress1_spec` proves every index in range"
)]
pub(crate) fn decompress1(msg: &[u8; 32]) -> Poly {
    let mut p = Poly::ZERO;
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 8`.
    while group < N / 8 {
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `8`.
        while i < 8 {
            let bit = i16::from((msg[group] >> i) & 1);
            p.0[8 * group + i] = (-bit) & ((Q + 1) / 2);
            i += 1;
        }
        group += 1;
    }
    p
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `compressed10_spec` proves every index in range"
)]
fn compressed10(p: &Poly) -> [u16; N] {
    let mut t = [0u16; N];
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N`.
    while i < N {
        t[i] = narrow_u16(compress10_value(u32::from(to_unsigned(p.0[i]))));
        i += 1;
    }
    t
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `compressed_small_spec` proves every index in range"
)]
fn compressed_small<const D: u32>(p: &Poly) -> [u8; N] {
    let mut t = [0u8; N];
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N`.
    while i < N {
        let value = to_unsigned(p.0[i]);
        let compressed = if D == 4 {
            compress4_value(value)
        } else {
            compress_value::<5>(value)
        };
        t[i] = compressed.to_le_bytes()[0] & ((1 << D) - 1);
        i += 1;
    }
    t
}

#[inline]
fn squeeze<const D: u32, const LANE: u32>(word: u64) -> u64 {
    let mut x = super::opaque(word);
    let mut d = D;
    let mut lane = LANE;
    // Bound: `lane` rises by one each pass to the constant `64`.
    while lane < 64 {
        let mut low = 0u64;
        let mut at = 0;
        // Bound: `at` rises by one each pass to the constant `64`.
        while at < 64 {
            low |= ((1 << d) - 1) << at;
            at += 2 * lane;
        }
        x = (x & low) | ((x >> (lane - d)) & (low << d));
        d *= 2;
        lane *= 2;
    }
    x
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `word16_spec` proves every index in range"
)]
fn word16(t: &[u16; N], i: usize) -> u64 {
    u64::from(t[4 * i])
        | (u64::from(t[4 * i + 1]) << 16)
        | (u64::from(t[4 * i + 2]) << 32)
        | (u64::from(t[4 * i + 3]) << 48)
}

pub(crate) fn compress10_secret(p: &Poly, out: &mut [u8; POLY_BYTES_10]) {
    let mut t = compressed10(p);
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N / 4`.
    while i < N / 4 {
        put::<5, _>(out, 5 * i, squeeze::<10, 16>(word16(&t, i)));
        i += 1;
    }
    t.wipe();
}

pub(crate) fn compress5_secret(p: &Poly, out: &mut [u8; POLY_BYTES_5]) {
    let mut t = compressed_small::<5>(p);
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N / 8`.
    while i < N / 8 {
        put::<5, _>(out, 5 * i, squeeze::<5, 8>(get::<8, N>(&t, 8 * i)));
        i += 1;
    }
    t.wipe();
}

pub(crate) fn compress4_secret(p: &Poly, out: &mut [u8; POLY_BYTES_4]) {
    let mut t = compressed_small::<4>(p);
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N / 8`.
    while i < N / 8 {
        put::<4, _>(out, 4 * i, squeeze::<4, 8>(get::<8, N>(&t, 8 * i)));
        i += 1;
    }
    t.wipe();
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "compressed values are below 2^11"
)]
const fn narrow_u16(x: u32) -> u16 {
    x as u16
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "callers pass values below q"
)]
const fn narrow(x: u64) -> i16 {
    x as i16
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "callers pass values below 2^11"
)]
const fn narrow_wide(x: u128) -> u64 {
    x as u64
}

const _: () = assert!(POLY_BYTES == N * 12 / 8);
const _: () = assert!(POLY_BYTES_11 == N * 11 / 8);
const _: () = assert!(POLY_BYTES_5 == N * 5 / 8);
const _: () = assert!(POLY_BYTES_10 == N * 10 / 8);
const _: () = assert!(POLY_BYTES_4 == N * 4 / 8);
