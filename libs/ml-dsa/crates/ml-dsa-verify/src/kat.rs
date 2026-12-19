use alloc::vec;
use alloc::vec::Vec;

use crate::arith::{MONT, caddq, caddq_poly, mont_mul, montgomery_reduce, reduce_poly};
use crate::encode::{hint_is_valid, hint_row, pack_bits, unpack_bits};
use crate::error::Refusal;
use crate::ntt::{ZETAS, invntt_tomont};
use crate::params::{Gamma2, N, ParameterSet, Q, RHO_BYTES, TR_BYTES};
use crate::rounding;
use crate::sample;
use crate::verify::{self, VerifyingKey};

pub type Poly = [i32; N];

pub const MODULUS: i32 = Q;

const MONT_SQUARED: i32 = 2_365_951;

const _: () = assert!(MONT_SQUARED as i64 == MONT as i64 * MONT as i64 % Q as i64);

#[expect(
    clippy::indexing_slicing,
    reason = "test support: an index out of range must stop the test"
)]
pub fn zeta(k: usize) -> i32 {
    assert!(k > 0 && k < N);
    caddq(montgomery_reduce(i64::from(ZETAS[k])))
}

#[expect(
    clippy::panic,
    reason = "test support: a divisor FIPS 204 does not have must stop the test"
)]
fn gamma2(divisor: i32) -> Gamma2 {
    match divisor {
        88 => Gamma2::QMinusOneOver88,
        32 => Gamma2::QMinusOneOver32,
        _ => panic!("γ2 is (q - 1)/88 or (q - 1)/32, not (q - 1)/{divisor}"),
    }
}

pub fn decompose(divisor: i32, r: i32) -> (i32, i32) {
    rounding::decompose(gamma2(divisor), r)
}

pub fn use_hint(divisor: i32, h: bool, r: i32) -> i32 {
    let gamma2 = gamma2(divisor);
    if h {
        rounding::use_hint_one(gamma2, r)
    } else {
        rounding::high_bits(gamma2, r)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "test support: an index out of range must stop the test"
)]
pub fn hint_bit_unpack(set: ParameterSet, y: &[u8]) -> Option<Vec<[bool; N]>> {
    let p = set.params();
    if y.len() != p.omega + p.k || !hint_is_valid(&p, y) {
        return None;
    }
    #[expect(
        clippy::disallowed_methods,
        reason = "test support: `k` is the parameter set's, at most 8"
    )]
    let mut h = Vec::with_capacity(p.k);
    for i in 0..p.k {
        let mut row = [false; N];
        for &position in hint_row(&p, y, i) {
            row[usize::from(position)] = true;
        }
        h.push(row);
    }
    Some(h)
}

pub fn ntt(w: &Poly) -> Poly {
    let mut a = *w;
    crate::ntt::ntt(&mut a);
    reduce_poly(&mut a);
    caddq_poly(&mut a);
    a
}

pub fn ntt_inverse(w_hat: &Poly) -> Poly {
    let mut a = *w_hat;
    invntt_tomont(&mut a);
    for c in &mut a {
        *c = caddq(montgomery_reduce(i64::from(*c)));
    }
    a
}

#[expect(
    clippy::indexing_slicing,
    reason = "test support: an index out of range must stop the test"
)]
pub fn multiply_ntt(a: &Poly, b: &Poly) -> Poly {
    let mut c = [0; N];
    for i in 0..N {
        c[i] = caddq(mont_mul(mont_mul(a[i], b[i]), MONT_SQUARED));
    }
    c
}

#[expect(
    clippy::indexing_slicing,
    reason = "test support: an index out of range must stop the test"
)]
pub fn expand_a(set: ParameterSet, rho: &[u8; RHO_BYTES]) -> Option<Vec<Vec<Poly>>> {
    let p = set.params();
    let mut a = vec![vec![[0; N]; p.l]; p.k];
    let entries = p.k * p.l;
    let mut e = 0;
    // Bound: `e` rises by at least one lane to `entries`.
    while e < entries {
        let lanes = verify::lanes(entries - e);
        let mut seeds = [[0u8; sample::A_SEED_BYTES]; 4];
        for (lane, seed) in seeds.iter_mut().enumerate().take(lanes) {
            *seed = sample::a_seed(rho, (e + lane) / p.l, (e + lane) % p.l);
        }
        let mut drawn = [[0; N]; 4];
        verify::sample_entries(&seeds, lanes, &mut drawn).ok()?;
        for (lane, poly) in drawn.iter().enumerate().take(lanes) {
            a[(e + lane) / p.l][(e + lane) % p.l] = *poly;
        }
        e += lanes;
    }
    Some(a)
}

pub fn sample_in_ball(set: ParameterSet, c_tilde: &[u8]) -> Option<Poly> {
    let mut c = [0; N];
    sample::sample_in_ball(c_tilde, set.params().tau, &mut c).ok()?;
    Some(c)
}

pub fn simple_bit_pack(w: &Poly, bits: u32) -> Vec<u8> {
    let mut out = vec![0; 32 * bits as usize];
    pack_bits(w, bits, &mut out);
    out
}

pub fn simple_bit_unpack(v: &[u8], bits: u32) -> Poly {
    let mut w = [0; N];
    unpack_bits(v, bits, &mut w);
    w
}

pub fn w1_encode(set: ParameterSet, w1: &[Poly]) -> Vec<u8> {
    let bits = set.params().gamma2.w1_bits();
    w1.iter()
        .flat_map(|row| simple_bit_pack(row, bits))
        .collect()
}

pub fn verify_internal(
    key: &VerifyingKey,
    m_prime: &[u8],
    signature: &[u8],
) -> Result<(), Refusal> {
    key.verify_internal(m_prime, signature)
}

pub fn verify_mu(key: &VerifyingKey, mu: &[u8; TR_BYTES], signature: &[u8]) -> Result<(), Refusal> {
    key.verify_mu(mu, signature)
}
