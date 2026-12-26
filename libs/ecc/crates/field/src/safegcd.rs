#![expect(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "signed 62-bit limbs move between i64, u64 and i128 as two's complement words, and a \
              limb is the low word of a column"
)]
#![expect(
    clippy::many_single_char_names,
    reason = "the names of the paper and of libsecp256k1: f, g, d, e and the matrix u, v, q, r"
)]

use ct_choice::hide;

const M62: u64 = u64::MAX >> 2;

const LIMBS: usize = 5;

const SCALE: u32 = 62;

const STEPS: u32 = 59;

const BATCHES: usize = 10;

#[derive(Clone, Copy)]
struct Transition {
    u: i64,
    v: i64,
    q: i64,
    r: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Modulus256 {
    limbs: [i64; LIMBS],
    inv62: u64,
}

impl Modulus256 {
    pub(crate) const fn new(p: &[u64; 4]) -> Self {
        assert!(p[0] & 1 == 1, "the modulus is odd");
        let mut x = p[0];
        let mut step = 0;
        // Bound: `step` rises by one each pass and stops at `5`.
        while step < 5 {
            x = x.wrapping_mul(2u64.wrapping_sub(p[0].wrapping_mul(x)));
            step += 1;
        }
        assert!(p[0].wrapping_mul(x) == 1, "x is p^-1 modulo 2^64");
        Self {
            limbs: to_signed62(p),
            inv62: x & M62,
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[inline]
const fn product(a: i64, b: i64) -> i128 {
    a as i128 * b as i128
}

#[cfg(target_arch = "wasm32")]
#[inline]
const fn product(a: i64, b: i64) -> i128 {
    const LOW: u64 = 0xffff_ffff;
    let (ua, ub) = (a as u64, b as u64);
    let (a0, a1, b0, b1) = (ua & LOW, ua >> 32, ub & LOW, ub >> 32);
    let (p00, p01, p10, p11) = (a0 * b0, a0 * b1, a1 * b0, a1 * b1);
    let middle = (p00 >> 32) + (p01 & LOW) + (p10 & LOW);
    let lo = (p00 & LOW) | (middle << 32);
    let hi = p11 + (p01 >> 32) + (p10 >> 32) + (middle >> 32);
    let hi = hi
        .wrapping_sub(ub & (a >> 63) as u64)
        .wrapping_sub(ua & (b >> 63) as u64);
    ((hi as u128) << 64 | lo as u128) as i128
}

const fn to_signed62(a: &[u64; 4]) -> [i64; LIMBS] {
    [
        (a[0] & M62) as i64,
        ((a[0] >> 62 | a[1] << 2) & M62) as i64,
        ((a[1] >> 60 | a[2] << 4) & M62) as i64,
        ((a[2] >> 58 | a[3] << 6) & M62) as i64,
        (a[3] >> 56) as i64,
    ]
}

const fn from_signed62(a: &[i64; LIMBS]) -> [u64; 4] {
    let [a0, a1, a2, a3, a4] = [
        a[0] as u64,
        a[1] as u64,
        a[2] as u64,
        a[3] as u64,
        a[4] as u64,
    ];
    [
        a0 | a1 << 62,
        a1 >> 2 | a2 << 60,
        a2 >> 4 | a3 << 58,
        a3 >> 6 | a4 << 56,
    ]
}

const fn divsteps(zeta: i64, f0: u64, g0: u64) -> (i64, Transition) {
    let (zeta, uv, qr) = packed(zeta, f0, g0, RUN);
    let (u, v, q, r) = (
        low_factor(uv),
        high_factor(uv),
        low_factor(qr),
        high_factor(qr),
    );
    let f1 = (u.wrapping_mul(f0 as i64)).wrapping_add(v.wrapping_mul(g0 as i64)) >> RUN;
    let g1 = (q.wrapping_mul(f0 as i64)).wrapping_add(r.wrapping_mul(g0 as i64)) >> RUN;
    let (zeta, ab, ce) = packed(zeta, f1 as u64, g1 as u64, STEPS - RUN);
    let (a, b, c, e) = (
        low_factor(ab),
        high_factor(ab),
        low_factor(ce),
        high_factor(ce),
    );
    (
        zeta,
        Transition {
            u: (a * u + b * q) << (SCALE - STEPS),
            v: (a * v + b * r) << (SCALE - STEPS),
            q: (c * u + e * q) << (SCALE - STEPS),
            r: (c * v + e * r) << (SCALE - STEPS),
        },
    )
}

const RUN: u32 = 30;

const fn packed(mut zeta: i64, mut f: u64, mut g: u64, steps: u32) -> (i64, u64, u64) {
    let (mut uv, mut qr) = (1u64, 1u64 << 32);
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `steps`, at most `RUN`.
    while i < steps {
        let negative = (zeta >> 63) as u64;
        let odd = (g & 1).wrapping_neg();
        let swap = negative & odd;
        let x = (f ^ negative).wrapping_sub(negative);
        let y = (uv ^ negative).wrapping_sub(negative);
        f ^= (f ^ g) & swap;
        uv ^= (uv ^ qr) & swap;
        g = g.wrapping_add(x & odd);
        qr = qr.wrapping_add(y & odd);
        zeta = (zeta ^ swap as i64) - 1;
        g >>= 1;
        uv <<= 1;
        i += 1;
    }
    (zeta, uv, qr)
}

const fn low_factor(word: u64) -> i64 {
    (word as u32 as i32) as i64
}

const fn high_factor(word: u64) -> i64 {
    (word as i64).wrapping_sub(low_factor(word)) >> 32
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `update_de_spec` proves every index in range"
)]
const fn update_de(
    d: &[i64; LIMBS],
    e: &[i64; LIMBS],
    t: &Transition,
    modulus: &Modulus256,
) -> ([i64; LIMBS], [i64; LIMBS]) {
    let (u, v, q, r) = (t.u, t.v, t.q, t.r);
    let m = &modulus.limbs;
    let sd = d[LIMBS - 1] >> 63;
    let se = e[LIMBS - 1] >> 63;
    let mut md = (t.u & sd) + (t.v & se);
    let mut me = (t.q & sd) + (t.r & se);
    let mut cd = product(u, d[0]) + product(v, e[0]);
    let mut ce = product(q, d[0]) + product(r, e[0]);
    md -= (modulus
        .inv62
        .wrapping_mul(cd as u64)
        .wrapping_add(md as u64)
        & M62) as i64;
    me -= (modulus
        .inv62
        .wrapping_mul(ce as u64)
        .wrapping_add(me as u64)
        & M62) as i64;
    cd += product(m[0], md);
    ce += product(m[0], me);
    cd >>= 62;
    ce >>= 62;
    let mut next_d = [0i64; LIMBS];
    let mut next_e = [0i64; LIMBS];
    let mut i = 1;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        cd += product(u, d[i]) + product(v, e[i]) + product(m[i], md);
        ce += product(q, d[i]) + product(r, e[i]) + product(m[i], me);
        next_d[i - 1] = (cd as u64 & M62) as i64;
        next_e[i - 1] = (ce as u64 & M62) as i64;
        cd >>= 62;
        ce >>= 62;
        i += 1;
    }
    next_d[LIMBS - 1] = cd as i64;
    next_e[LIMBS - 1] = ce as i64;
    (next_d, next_e)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `update_fg_spec` proves every index in range"
)]
const fn update_fg(
    f: &[i64; LIMBS],
    g: &[i64; LIMBS],
    t: &Transition,
) -> ([i64; LIMBS], [i64; LIMBS]) {
    let (u, v, q, r) = (t.u, t.v, t.q, t.r);
    let mut cf = product(u, f[0]) + product(v, g[0]);
    let mut cg = product(q, f[0]) + product(r, g[0]);
    cf >>= 62;
    cg >>= 62;
    let mut next_f = [0i64; LIMBS];
    let mut next_g = [0i64; LIMBS];
    let mut i = 1;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        cf += product(u, f[i]) + product(v, g[i]);
        cg += product(q, f[i]) + product(r, g[i]);
        next_f[i - 1] = (cf as u64 & M62) as i64;
        next_g[i - 1] = (cg as u64 & M62) as i64;
        cf >>= 62;
        cg >>= 62;
        i += 1;
    }
    next_f[LIMBS - 1] = cf as i64;
    next_g[LIMBS - 1] = cg as i64;
    (next_f, next_g)
}

fn normalize(x: &[i64; LIMBS], sign: i64, modulus: &Modulus256) -> [i64; LIMBS] {
    let add = mask(x[LIMBS - 1] >> 63);
    let negate = mask(sign >> 63);
    let r = carry(&add_masked(x, &modulus.limbs, add, negate));
    let add = mask(r[LIMBS - 1] >> 63);
    carry(&add_masked(&r, &modulus.limbs, add, 0))
}

fn mask(sign: i64) -> i64 {
    hide(sign.cast_unsigned()).cast_signed()
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `add_masked_spec` proves every index in range"
)]
const fn add_masked(x: &[i64; LIMBS], m: &[i64; LIMBS], mask: i64, negate: i64) -> [i64; LIMBS] {
    let mut out = [0i64; LIMBS];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        out[i] = ((x[i] + (m[i] & mask)) ^ negate) - negate;
        i += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `carry_spec` proves every index in range"
)]
const fn carry(x: &[i64; LIMBS]) -> [i64; LIMBS] {
    let mut r = *x;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS - 1`.
    while i < LIMBS - 1 {
        r[i + 1] += r[i] >> 62;
        r[i] &= M62 as i64;
        i += 1;
    }
    r
}

pub(crate) fn invert(x: &[u64; 4], modulus: &Modulus256) -> [u64; 4] {
    let mut d = [0i64; LIMBS];
    let mut e = [0i64; LIMBS];
    e[0] = 1;
    let mut f = modulus.limbs;
    let mut g = to_signed62(x);
    let mut zeta = -1i64;
    let mut batch = 0;
    // Bound: `batch` rises by one each pass and stops at `BATCHES`.
    while batch < BATCHES {
        let (next, t) = divsteps(zeta, f[0] as u64, g[0] as u64);
        zeta = next;
        (d, e) = update_de(&d, &e, &t, modulus);
        (f, g) = update_fg(&f, &g, &t);
        batch += 1;
    }
    from_signed62(&normalize(&d, f[LIMBS - 1], modulus))
}
