use keccak_kmac::Shake256;

use crate::arith::{caddq_poly, reduce_poly};
use crate::encode::{hint_is_valid, hint_row, pack_bits, unpack_t1, unpack_z};
use crate::error::{KeyError, Refusal};
use crate::ntt::{invntt_tomont, ntt, pointwise_acc, pointwise_sub};
use crate::params::{
    C_TILDE_MAX_BYTES, CONTEXT_MAX_BYTES, D, K_MAX, L_MAX, N, ParameterSet, Params, RHO_BYTES,
    TR_BYTES,
};
use crate::prehash::PreHash;
use crate::rounding::use_hint_row;
use crate::sample::{
    A_SEED_BYTES, SamplingBound, a_seed, rej_ntt_poly, rej_ntt_poly_x2, rej_ntt_poly_x4,
    sample_in_ball,
};

const W1_POLY_MAX_BYTES: usize = 192;

const A_ENTRIES_MAX: usize = K_MAX * L_MAX;

impl From<SamplingBound> for Refusal {
    fn from(_: SamplingBound) -> Self {
        Self::SamplingBound
    }
}

#[derive(Clone)]
pub struct VerifyingKey {
    set: ParameterSet,
    rho: [u8; RHO_BYTES],
    tr: [u8; TR_BYTES],
    t1_hat: [[i32; N]; K_MAX],
}

impl VerifyingKey {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `decode_spec` proves every index in range"
    )]
    pub fn decode(set: ParameterSet, encoded: &[u8]) -> Result<Self, KeyError> {
        let p = set.params();
        if encoded.len() != p.public_key_bytes() {
            return Err(KeyError::Length);
        }
        let mut key = Self {
            set,
            rho: [0; RHO_BYTES],
            tr: [0; TR_BYTES],
            t1_hat: [[0; N]; K_MAX],
        };
        key.rho.copy_from_slice(&encoded[..RHO_BYTES]);
        keccak_kmac::shake256(encoded, &mut key.tr);
        let t1_bytes = &encoded[RHO_BYTES..];
        let mut i = 0;
        // Bound: `i` rises by one to `p.k`.
        while i < p.k {
            let row = &mut key.t1_hat[i];
            unpack_t1(t1_bytes, i, row);
            let mut j = 0;
            // Bound: `j` rises by one to N.
            while j < N {
                row[j] <<= D;
                j += 1;
            }
            ntt(row);
            reduce_poly(row);
            i += 1;
        }
        Ok(key)
    }

    pub fn parameter_set(&self) -> ParameterSet {
        self.set
    }

    pub fn verify(&self, message: &[u8], context: &[u8], signature: &[u8]) -> Result<(), Refusal> {
        let ctx_len = context_len(context)?;
        let mut h = self.mu_absorber();
        h.update(&[0, ctx_len]);
        h.update(context);
        h.update(message);
        self.verify_mu(&squeeze_mu(h), signature)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `verify_prehash_correct` proves every index in range"
    )]
    pub fn verify_prehash(
        &self,
        pre_hash: PreHash,
        message: &[u8],
        context: &[u8],
        signature: &[u8],
    ) -> Result<(), Refusal> {
        let ctx_len = context_len(context)?;
        let digest = pre_hash.digest(message);
        let mut h = self.mu_absorber();
        h.update(&[1, ctx_len]);
        h.update(context);
        h.update(&pre_hash.oid());
        h.update(&digest[..pre_hash.digest_len()]);
        self.verify_mu(&squeeze_mu(h), signature)
    }

    #[cfg(feature = "kat")]
    pub(crate) fn verify_internal(&self, m_prime: &[u8], signature: &[u8]) -> Result<(), Refusal> {
        let mut h = self.mu_absorber();
        h.update(m_prime);
        self.verify_mu(&squeeze_mu(h), signature)
    }

    fn mu_absorber(&self) -> Shake256 {
        let mut h = Shake256::new();
        h.update(&self.tr);
        h
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `verify_mu_spec` proves every index in range"
    )]
    pub(crate) fn verify_mu(&self, mu: &[u8; TR_BYTES], signature: &[u8]) -> Result<(), Refusal> {
        let p = self.set.params();
        if signature.len() != p.signature_bytes() {
            return Err(Refusal::SignatureLength);
        }
        let (c_tilde, rest) = signature.split_at(p.c_tilde_bytes);
        let (z_bytes, hint) = rest.split_at(p.l * p.z_poly_bytes());
        if !hint_is_valid(&p, hint) {
            return Err(Refusal::Hint);
        }
        let mut z_hat = [[0i32; N]; L_MAX];
        decode_z_ntt(&p, z_bytes, &mut z_hat)?;
        let mut c_hat = [0i32; N];
        sample_in_ball(c_tilde, p.tau, &mut c_hat)?;
        ntt(&mut c_hat);
        let mut w = [[0i32; N]; K_MAX];
        accumulate_az(&p, &self.rho, &z_hat, &mut w)?;
        let mut h = Shake256::new();
        h.update(mu);
        let mut i = 0;
        // Bound: `i` rises by one to `p.k`.
        while i < p.k {
            pointwise_sub(&mut w[i], &c_hat, &self.t1_hat[i]);
            w1_row(&p, hint_row(&p, hint, i), &mut w[i]);
            let mut packed = [0u8; W1_POLY_MAX_BYTES];
            let len = p.w1_poly_bytes();
            pack_bits(&w[i], p.gamma2.w1_bits(), &mut packed[..len]);
            h.update(&packed[..len]);
            i += 1;
        }
        let mut c_tilde_prime = [0u8; C_TILDE_MAX_BYTES];
        h.finalize().squeeze(&mut c_tilde_prime[..p.c_tilde_bytes]);
        if c_tilde_prime[..p.c_tilde_bytes] == *c_tilde {
            Ok(())
        } else {
            Err(Refusal::ChallengeMismatch)
        }
    }
}

fn context_len(context: &[u8]) -> Result<u8, Refusal> {
    if context.len() > CONTEXT_MAX_BYTES {
        return Err(Refusal::ContextTooLong);
    }
    u8::try_from(context.len()).map_err(|_| Refusal::ContextTooLong)
}

fn squeeze_mu(h: Shake256) -> [u8; TR_BYTES] {
    let mut mu = [0u8; TR_BYTES];
    h.finalize().squeeze(&mut mu);
    mu
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_z_ntt_spec` proves every index in range"
)]
fn decode_z_ntt(p: &Params, z_bytes: &[u8], z_hat: &mut [[i32; N]; L_MAX]) -> Result<(), Refusal> {
    let bound = p.gamma1() - p.beta;
    let mut i = 0;
    // Bound: `i` rises by one to `p.l`, or the loop returns.
    while i < p.l {
        let row = &mut z_hat[i];
        unpack_z(p, z_bytes, i, row);
        if !below(row, bound) {
            return Err(Refusal::ZTooLarge);
        }
        ntt(row);
        i += 1;
    }
    Ok(())
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `below_spec` proves every index in range"
)]
fn below(row: &[i32; N], bound: i32) -> bool {
    let mut j = 0;
    // Bound: `j` rises by one to N, or the loop returns.
    while j < N {
        if row[j].abs() >= bound {
            return false;
        }
        j += 1;
    }
    true
}

#[expect(clippy::many_single_char_names, reason = "the names are FIPS 204's")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `accumulate_az_spec` proves every index in range"
)]
fn accumulate_az(
    p: &Params,
    rho: &[u8; RHO_BYTES],
    z_hat: &[[i32; N]; L_MAX],
    w: &mut [[i32; N]; K_MAX],
) -> Result<(), SamplingBound> {
    let entries = p.k * p.l;
    assert!(entries <= A_ENTRIES_MAX);
    let mut a = [[0i32; N]; 4];
    let mut seeds = [[0u8; A_SEED_BYTES]; 4];
    let mut e = 0;
    // Bound: `e` rises by `lanes`, at least one, to `entries`.
    while e < entries {
        let lanes = lanes(entries - e);
        let mut lane = 0;
        // Bound: `lane` rises by one to `lanes`.
        while lane < lanes {
            seeds[lane] = a_seed(rho, (e + lane) / p.l, (e + lane) % p.l);
            lane += 1;
        }
        sample_entries(&seeds, lanes, &mut a)?;
        let mut lane = 0;
        // Bound: `lane` rises by one to `lanes`.
        while lane < lanes {
            let (r, s) = ((e + lane) / p.l, (e + lane) % p.l);
            pointwise_acc(&mut w[r], &a[lane], &z_hat[s]);
            lane += 1;
        }
        e += lanes;
    }
    Ok(())
}

pub(crate) fn lanes(remaining: usize) -> usize {
    match remaining {
        1 => 1,
        2 | 3 => 2,
        _ => 4,
    }
}

pub(crate) fn sample_entries(
    seeds: &[[u8; A_SEED_BYTES]; 4],
    lanes: usize,
    a: &mut [[i32; N]; 4],
) -> Result<(), SamplingBound> {
    match lanes {
        4 => rej_ntt_poly_x4(seeds, a),
        2 => rej_ntt_poly_x2(seeds, a),
        _ => {
            assert_eq!(lanes, 1);
            rej_ntt_poly(&seeds[0], &mut a[0])
        }
    }
}

fn w1_row(p: &Params, positions: &[u8], w: &mut [i32; N]) {
    reduce_poly(w);
    invntt_tomont(w);
    caddq_poly(w);
    use_hint_row(p.gamma2, positions, w);
}
