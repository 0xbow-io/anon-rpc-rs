use ct_wipe::Wipe;

pub(crate) const N: usize = 256;
pub(crate) const Q: i16 = 3329;
const Q32: i32 = 3329;
const QINV: i16 = -3327;
const _: () = assert!(QINV.wrapping_mul(Q) == 1);
const MONT: i32 = 2285;
const _: () = assert!((1 << 16) % Q32 == MONT);

#[derive(Clone, Copy)]
pub(crate) struct Poly(pub(crate) [i16; N]);

impl Poly {
    pub(crate) const ZERO: Self = Self([0; N]);
}

impl Wipe for Poly {
    #[inline]
    fn wipe(&mut self) {
        self.0.wipe();
    }
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "Montgomery reduction keeps the low 16 bits"
)]
pub(crate) const fn mont_reduce(a: i32) -> i16 {
    let t = (a as i16).wrapping_mul(QINV);
    ((a - (t as i32) * Q32) >> 16) as i16
}

#[inline]
pub(crate) const fn fqmul(a: i16, b: i16) -> i16 {
    mont_reduce(a as i32 * b as i32)
}

#[inline]
pub(crate) const fn barrett_reduce(a: i16) -> i16 {
    const V: i32 = ((1 << 26) + Q32 / 2) / Q32;
    let t = ((V * a as i32 + (1 << 25)) >> 26) as i16;
    a.wrapping_sub(t.wrapping_mul(Q))
}

#[inline]
pub(crate) const fn to_unsigned(a: i16) -> u16 {
    (a + ((a >> 15) & Q)).cast_unsigned()
}

const fn bitrev7(i: usize) -> usize {
    let mut r = 0;
    let mut b = 0;
    // Bound: `b` rises by one each pass to the constant `7`.
    while b < 7 {
        r |= ((i >> b) & 1) << (6 - b);
        b += 1;
    }
    r
}

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
pub(crate) const ZETAS: [i16; 128] = {
    let mut z = [0i16; 128];
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `128`.
    while i < 128 {
        let e = bitrev7(i);
        let mut v: i32 = 1;
        let mut k = 0;
        // Bound: `k` rises by one each pass to `e = BitRev7(i)`, which is below 128.
        while k < e {
            v = v * 17 % Q32;
            k += 1;
        }
        v = v * MONT % Q32;
        if v > Q32 / 2 {
            v -= Q32;
        }
        #[expect(clippy::cast_possible_truncation, reason = "v is in (-q/2, q/2]")]
        {
            z[i] = v as i16;
        }
        i += 1;
    }
    z
};

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `ntt_layer_spec` proves every index in range"
)]
fn ntt_layer<const LEN: usize, const BLOCK: usize>(r: &mut [i16; N], zetas: &[i16]) {
    assert!(BLOCK == 2 * LEN && N.is_multiple_of(BLOCK) && zetas.len() == N / BLOCK);
    let mut block = 0;
    // Bound: `block` rises by one each pass to the constant `N / BLOCK`.
    while block < N / BLOCK {
        let zeta = zetas[block];
        let base = block * BLOCK;
        let mut j = base;
        // Bound: `j` rises by one each pass through the block's first `LEN` coefficients.
        while j < base + LEN {
            let t = fqmul(zeta, r[j + LEN]);
            r[j + LEN] = r[j] - t;
            r[j] += t;
            j += 1;
        }
        block += 1;
    }
}

const _: () = assert!((Q32 - 1) + 7 * (Q32 - 1) <= i16::MAX as i32);

#[inline]
pub(crate) fn ntt(p: &mut Poly) {
    let r = &mut p.0;
    ntt_layer::<128, 256>(r, &ZETAS[1..2]);
    ntt_layer::<64, 128>(r, &ZETAS[2..4]);
    ntt_layer::<32, 64>(r, &ZETAS[4..8]);
    ntt_layer::<16, 32>(r, &ZETAS[8..16]);
    ntt_layer::<8, 16>(r, &ZETAS[16..32]);
    ntt_layer::<4, 8>(r, &ZETAS[32..64]);
    ntt_layer::<2, 4>(r, &ZETAS[64..128]);
}

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const INV_ZETAS: [i16; 127] = {
    let mut z = [0i16; 127];
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `127`.
    while i < 127 {
        z[i] = ZETAS[127 - i];
        i += 1;
    }
    z
};

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `invntt_layer_spec` proves every index in range"
)]
fn invntt_layer<const LEN: usize, const BLOCK: usize, const REDUCE: bool>(
    r: &mut [i16; N],
    zetas: &[i16],
) {
    assert!(BLOCK == 2 * LEN && N.is_multiple_of(BLOCK) && zetas.len() == N / BLOCK);
    let mut block = 0;
    // Bound: `block` rises by one each pass to the constant `N / BLOCK`.
    while block < N / BLOCK {
        let zeta = zetas[block];
        let base = block * BLOCK;
        let mut j = base;
        // Bound: `j` rises by one each pass through the block's first `LEN` coefficients.
        while j < base + LEN {
            let (a, b) = (r[j], r[j + LEN]);
            let sum = a + b;
            r[j + LEN] = fqmul(zeta, b - a);
            r[j] = if REDUCE { barrett_reduce(sum) } else { sum };
            j += 1;
        }
        block += 1;
    }
}

const INVNTT_REDUCE: [bool; 6] = [false, false, true, false, false, true];

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn invntt_schedule_fits() -> bool {
    const MAX: i32 = i16::MAX as i32;
    let mut bound = Q32 - 1;
    let mut layer = 0;
    while layer < INVNTT_REDUCE.len() {
        if 2 * bound > MAX {
            return false;
        }
        let sums = if INVNTT_REDUCE[layer] {
            (Q32 - 1) / 2
        } else {
            2 * bound
        };
        bound = if sums > Q32 - 1 { sums } else { Q32 - 1 };
        layer += 1;
    }
    2 * bound <= MAX && 2 * bound * (Q32 / 2) < Q32 << 15
}

const _: () = assert!(invntt_schedule_fits());

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `invntt_tomont_spec` proves every index in range"
)]
pub(crate) fn invntt_tomont(p: &mut Poly) {
    const F: i16 = 1441;
    const _: () = assert!(F as i64 * 128 % Q as i64 == (1 << 32) % Q as i64);
    const ZETA_F: i16 = fqmul(INV_ZETAS[126], F);
    let r = &mut p.0;
    invntt_layer::<2, 4, { INVNTT_REDUCE[0] }>(r, &INV_ZETAS[0..64]);
    invntt_layer::<4, 8, { INVNTT_REDUCE[1] }>(r, &INV_ZETAS[64..96]);
    invntt_layer::<8, 16, { INVNTT_REDUCE[2] }>(r, &INV_ZETAS[96..112]);
    invntt_layer::<16, 32, { INVNTT_REDUCE[3] }>(r, &INV_ZETAS[112..120]);
    invntt_layer::<32, 64, { INVNTT_REDUCE[4] }>(r, &INV_ZETAS[120..124]);
    invntt_layer::<64, 128, { INVNTT_REDUCE[5] }>(r, &INV_ZETAS[124..126]);
    let mut low = 0;
    // Bound: `low` rises by one each pass to the constant `N / 2`.
    while low < N / 2 {
        let (top, bottom) = (r[low], r[low + N / 2]);
        r[low + N / 2] = fqmul(ZETA_F, bottom - top);
        r[low] = fqmul(top + bottom, F);
        low += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `reduce_spec` proves every index in range"
)]
pub(crate) fn reduce(p: &mut Poly) {
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N`.
    while i < N {
        p.0[i] = barrett_reduce(p.0[i]);
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `to_mont_spec` proves every index in range"
)]
pub(crate) fn to_mont(p: &mut Poly) {
    const F: i16 = 1353;
    const _: () = assert!((1 << 32) % (Q as i64) == F as i64);
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N`.
    while i < N {
        p.0[i] = fqmul(p.0[i], F);
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `add_assign_spec` proves every index in range"
)]
pub(crate) fn add_assign(a: &mut Poly, b: &Poly) {
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N`.
    while i < N {
        a.0[i] += b.0[i];
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `sub_from_spec` proves every index in range"
)]
pub(crate) fn sub_from(a: &mut Poly, b: &Poly) {
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N`.
    while i < N {
        a.0[i] = b.0[i] - a.0[i];
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `basemul_acc_spec` proves every index in range"
)]
pub(crate) fn basemul_acc<const K: usize>(r: &mut Poly, a: &[Poly; K], b: &[Poly; K]) {
    let mut i = 0;
    // Bound: `i` rises by one each pass to the constant `N / 4`.
    while i < N / 4 {
        let zeta = i32::from(ZETAS[64 + i]);
        basemul_pair(r, a, b, 4 * i, zeta);
        basemul_pair(r, a, b, 4 * i + 2, -zeta);
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `basemul_pair_spec` proves every index in range"
)]
fn basemul_pair<const K: usize>(
    r: &mut Poly,
    a: &[Poly; K],
    b: &[Poly; K],
    first: usize,
    zeta: i32,
) {
    let mut c0: i32 = 0;
    let mut c1: i32 = 0;
    let mut term = 0;
    // Bound: `term` rises by one each pass to the constant `K`.
    while term < K {
        let (a0, a1) = (i32::from(a[term].0[first]), i32::from(a[term].0[first + 1]));
        let (b0, b1) = (i32::from(b[term].0[first]), i32::from(b[term].0[first + 1]));
        c0 += i32::from(mont_reduce(a1 * b1)) * zeta + a0 * b0;
        c1 += a0 * b1 + a1 * b0;
        term += 1;
    }
    r.0[first] = mont_reduce(c0);
    r.0[first + 1] = mont_reduce(c1);
}
