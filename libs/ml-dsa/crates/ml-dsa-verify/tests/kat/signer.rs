use keccak_kmac::Shake256;
use ml_dsa_verify::kat::{
    self, MODULUS as Q, Poly, expand_a, multiply_ntt, ntt, ntt_inverse, sample_in_ball,
    simple_bit_pack, simple_bit_unpack, w1_encode,
};
use ml_dsa_verify::{ParameterSet, PreHash};

const D: u32 = 13;
const SIGN_PASSES_MAX: usize = 814;
const REJ_BOUNDED_BYTES_MAX: usize = 481;

#[derive(Clone, Copy)]
pub struct Table1 {
    pub set: ParameterSet,
    pub k: usize,
    pub l: usize,
    pub eta: i32,
    pub tau: usize,
    pub lambda4: usize,
    pub gamma1: i32,
    pub gamma2_divisor: i32,
    pub omega: usize,
}

impl Table1 {
    pub fn of(set: ParameterSet) -> Self {
        match set {
            ParameterSet::MlDsa44 => Self {
                set,
                k: 4,
                l: 4,
                eta: 2,
                tau: 39,
                lambda4: 32,
                gamma1: 1 << 17,
                gamma2_divisor: 88,
                omega: 80,
            },
            ParameterSet::MlDsa65 => Self {
                set,
                k: 6,
                l: 5,
                eta: 4,
                tau: 49,
                lambda4: 48,
                gamma1: 1 << 19,
                gamma2_divisor: 32,
                omega: 55,
            },
            ParameterSet::MlDsa87 => Self {
                set,
                k: 8,
                l: 7,
                eta: 2,
                tau: 60,
                lambda4: 64,
                gamma1: 1 << 19,
                gamma2_divisor: 32,
                omega: 75,
            },
        }
    }

    fn gamma2(&self) -> i32 {
        (Q - 1) / self.gamma2_divisor
    }

    fn beta(&self) -> i32 {
        i32::try_from(self.tau).unwrap() * self.eta
    }

    fn eta_bits(&self) -> u32 {
        if self.eta == 2 { 3 } else { 4 }
    }

    fn z_bits(&self) -> u32 {
        1 + self.gamma1.trailing_zeros()
    }

    pub fn sk_len(&self) -> usize {
        128 + 32 * ((self.k + self.l) * self.eta_bits() as usize + 13 * self.k)
    }
}

pub fn h(parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut absorber = Shake256::new();
    for part in parts {
        absorber.update(part);
    }
    let mut out = vec![0; len];
    absorber.finalize().squeeze(&mut out);
    out
}

fn modq(x: i64) -> i32 {
    i32::try_from(x.rem_euclid(i64::from(Q))).unwrap()
}

fn centered(x: i32) -> i32 {
    let r = modq(i64::from(x));
    if r > (Q - 1) / 2 { r - Q } else { r }
}

fn norm(v: &[Poly]) -> i32 {
    v.iter()
        .flat_map(|p| p.iter())
        .map(|&x| centered(x).abs())
        .max()
        .unwrap_or(0)
}

fn add(a: &Poly, b: &Poly) -> Poly {
    std::array::from_fn(|i| modq(i64::from(a[i]) + i64::from(b[i])))
}

fn sub(a: &Poly, b: &Poly) -> Poly {
    std::array::from_fn(|i| modq(i64::from(a[i]) - i64::from(b[i])))
}

fn mat_vec(a: &[Vec<Poly>], v: &[Poly]) -> Vec<Poly> {
    let v_hat: Vec<Poly> = v.iter().map(|p| ntt(&reduced(p))).collect();
    a.iter()
        .map(|row| {
            let mut acc = [0; 256];
            for (entry, vj) in row.iter().zip(&v_hat) {
                acc = add(&acc, &multiply_ntt(entry, vj));
            }
            ntt_inverse(&acc)
        })
        .collect()
}

fn reduced(p: &Poly) -> Poly {
    std::array::from_fn(|i| modq(i64::from(p[i])))
}

fn scale(c_hat: &Poly, v: &[Poly]) -> Vec<Poly> {
    v.iter()
        .map(|p| ntt_inverse(&multiply_ntt(c_hat, &ntt(&reduced(p)))))
        .collect()
}

fn coeff_from_half_byte(eta: i32, b: u8) -> Option<i32> {
    match eta {
        2 if b < 15 => Some(2 - i32::from(b % 5)),
        4 if b < 9 => Some(4 - i32::from(b)),
        _ => None,
    }
}

fn rej_bounded_poly(eta: i32, seed: &[u8]) -> Poly {
    let stream = h(&[seed], REJ_BOUNDED_BYTES_MAX);
    let mut a = [0; 256];
    let mut j = 0;
    for &z in &stream {
        for half in [z & 15, z >> 4] {
            if let Some(x) = coeff_from_half_byte(eta, half)
                && j < 256
            {
                a[j] = x;
                j += 1;
            }
        }
        if j == 256 {
            return a;
        }
    }
    panic!("RejBoundedPoly reached Appendix C's limit");
}

fn expand_s(p: &Table1, rho_prime: &[u8]) -> (Vec<Poly>, Vec<Poly>) {
    let draw = |r: usize| {
        let counter = u16::try_from(r).expect("below 2^16").to_le_bytes();
        rej_bounded_poly(p.eta, &[rho_prime, &counter].concat())
    };
    (
        (0..p.l).map(draw).collect(),
        (p.l..p.l + p.k).map(draw).collect(),
    )
}

pub fn power2round(r: i32) -> (i32, i32) {
    let r_plus = modq(i64::from(r));
    let mut r0 = r_plus % (1 << D);
    if r0 > 1 << (D - 1) {
        r0 -= 1 << D;
    }
    ((r_plus - r0) >> D, r0)
}

fn bit_pack(w: &Poly, b: i32, bits: u32) -> Vec<u8> {
    simple_bit_pack(&std::array::from_fn(|i| b - w[i]), bits)
}

fn bit_unpack(v: &[u8], b: i32, bits: u32) -> Poly {
    simple_bit_unpack(v, bits).map(|x| b - x)
}

pub fn keygen_internal(p: &Table1, xi: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    if xi.len() != 32 {
        return None;
    }
    let k_l = [u8::try_from(p.k).unwrap(), u8::try_from(p.l).unwrap()];
    let seed = h(&[xi, &k_l], 128);
    let (rho, rho_prime, key) = (&seed[..32], &seed[32..96], &seed[96..]);
    let a = expand_a(p.set, rho.try_into().unwrap())?;
    let (s1, s2) = expand_s(p, rho_prime);
    let t: Vec<Poly> = mat_vec(&a, &s1)
        .iter()
        .zip(&s2)
        .map(|(as1, s2i)| add(as1, &reduced(s2i)))
        .collect();
    let split: Vec<(Poly, Poly)> = t
        .iter()
        .map(|row| {
            let pairs = row.map(power2round);
            (pairs.map(|(r1, _)| r1), pairs.map(|(_, r0)| r0))
        })
        .collect();
    let mut pk = rho.to_vec();
    for (t1, _) in &split {
        pk.extend(simple_bit_pack(t1, 10));
    }
    let tr = h(&[&pk], 64);
    let mut sk = [rho, key, &tr].concat();
    for s in s1.iter().chain(&s2) {
        sk.extend(bit_pack(s, p.eta, p.eta_bits()));
    }
    for (_, t0) in &split {
        sk.extend(bit_pack(t0, 1 << (D - 1), D));
    }
    Some((pk, sk))
}

struct PrivateKey {
    rho: [u8; 32],
    key: Vec<u8>,
    s1: Vec<Poly>,
    s2: Vec<Poly>,
    t0: Vec<Poly>,
}

fn sk_decode(p: &Table1, sk: &[u8]) -> (PrivateKey, Vec<u8>) {
    let s_bytes = 32 * p.eta_bits() as usize;
    let mut at = 128;
    let mut take = |n: usize, bytes: usize, b: i32, bits: u32| -> Vec<Poly> {
        (0..n)
            .map(|_| {
                let poly = bit_unpack(&sk[at..at + bytes], b, bits);
                at += bytes;
                poly
            })
            .collect()
    };
    let s1 = take(p.l, s_bytes, p.eta, p.eta_bits());
    let s2 = take(p.k, s_bytes, p.eta, p.eta_bits());
    let t0 = take(p.k, 32 * D as usize, 1 << (D - 1), D);
    let private = PrivateKey {
        rho: sk[..32].try_into().unwrap(),
        key: sk[32..64].to_vec(),
        s1,
        s2,
        t0,
    };
    (private, sk[64..128].to_vec())
}

fn expand_mask(p: &Table1, rho2: &[u8], kappa: usize) -> Vec<Poly> {
    let bits = p.z_bits();
    (0..p.l)
        .map(|r| {
            let counter = u16::try_from(kappa + r).unwrap().to_le_bytes();
            bit_unpack(&h(&[rho2, &counter], 32 * bits as usize), p.gamma1, bits)
        })
        .collect()
}

fn hint_bit_pack(p: &Table1, hint: &[[bool; 256]]) -> Vec<u8> {
    let mut y = vec![0u8; p.omega + p.k];
    let mut index = 0;
    for (i, row) in hint.iter().enumerate() {
        for (j, &one) in row.iter().enumerate() {
            if one {
                y[index] = u8::try_from(j).unwrap();
                index += 1;
            }
        }
        y[p.omega + i] = u8::try_from(index).unwrap();
    }
    y
}

pub fn hint_bit_pack_rows(set: ParameterSet, hint: &[[bool; 256]]) -> Vec<u8> {
    hint_bit_pack(&Table1::of(set), hint)
}

pub fn sign_internal(p: &Table1, sk: &[u8], message: Message<'_>, rnd: &[u8]) -> Option<Vec<u8>> {
    if sk.len() != p.sk_len() || rnd.len() != 32 {
        return None;
    }
    let (sk, tr) = sk_decode(p, sk);
    let a = expand_a(p.set, &sk.rho)?;
    let mu = match message {
        Message::Formatted(m_prime) => h(&[&tr, m_prime], 64),
        Message::Mu(mu) if mu.len() == 64 => mu.to_vec(),
        Message::Mu(_) => return None,
    };
    let rho2 = h(&[&sk.key, rnd, &mu], 64);
    let mut kappa = 0;
    for _ in 0..SIGN_PASSES_MAX {
        if let Some(sigma) = sign_pass(p, &a, &sk, &mu, &rho2, kappa) {
            return Some(sigma);
        }
        kappa += p.l;
    }
    panic!("Sign_internal reached Appendix C's limit");
}

#[derive(Clone, Copy)]
pub enum Message<'a> {
    Formatted(&'a [u8]),
    Mu(&'a [u8]),
}

#[expect(clippy::many_single_char_names, reason = "the names are FIPS 204's")]
fn sign_pass(
    p: &Table1,
    a: &[Vec<Poly>],
    PrivateKey { s1, s2, t0, .. }: &PrivateKey,
    mu: &[u8],
    rho2: &[u8],
    kappa: usize,
) -> Option<Vec<u8>> {
    let y = expand_mask(p, rho2, kappa);
    let w = mat_vec(a, &y);
    let w1: Vec<Poly> = w
        .iter()
        .map(|row| row.map(|r| kat::use_hint(p.gamma2_divisor, false, r)))
        .collect();
    let c_tilde = h(&[mu, &w1_encode(p.set, &w1)], p.lambda4);
    let c_hat = ntt(&sample_in_ball(p.set, &c_tilde)?.map(|x| modq(i64::from(x))));
    let z: Vec<Poly> = y
        .iter()
        .zip(scale(&c_hat, s1))
        .map(|(yi, cs1)| add(&reduced(yi), &cs1))
        .collect();
    let w_cs2: Vec<Poly> = w
        .iter()
        .zip(scale(&c_hat, s2))
        .map(|(wi, c)| sub(wi, &c))
        .collect();
    let r0: Vec<Poly> = w_cs2
        .iter()
        .map(|row| row.map(|r| kat::decompose(p.gamma2_divisor, r).1))
        .collect();
    if norm(&z) >= p.gamma1 - p.beta() || norm(&r0) >= p.gamma2() - p.beta() {
        return None;
    }
    let ct0 = scale(&c_hat, t0);
    let hint: Vec<[bool; 256]> = ct0
        .iter()
        .zip(&w_cs2)
        .map(|(ct, r)| {
            std::array::from_fn(|j| {
                let high = |x: i32| kat::use_hint(p.gamma2_divisor, false, x);
                high(r[j]) != high(modq(i64::from(r[j]) + i64::from(ct[j])))
            })
        })
        .collect();
    let ones: usize = hint
        .iter()
        .map(|row| row.iter().filter(|&&b| b).count())
        .sum();
    if norm(&ct0) >= p.gamma2() || ones > p.omega {
        return None;
    }
    let mut sigma = c_tilde;
    for zi in &z {
        sigma.extend(bit_pack(&zi.map(centered), p.gamma1, p.z_bits()));
    }
    sigma.extend(hint_bit_pack(p, &hint));
    Some(sigma)
}

pub fn pk_from_sk(p: &Table1, sk: &[u8]) -> Vec<u8> {
    let (PrivateKey { rho, s1, s2, .. }, _) = sk_decode(p, sk);
    let a = expand_a(p.set, &rho).expect("ExpandA within its limit");
    let mut pk = rho.to_vec();
    for (as1, s2i) in mat_vec(&a, &s1).iter().zip(&s2) {
        pk.extend(simple_bit_pack(
            &add(as1, &reduced(s2i)).map(|r| power2round(r).0),
            10,
        ));
    }
    pk
}

pub fn sign(
    p: &Table1,
    sk: &[u8],
    message: &[u8],
    ctx: &[u8],
    pre_hash: Option<PreHash>,
    rnd: &[u8],
) -> Option<Vec<u8>> {
    if ctx.len() > 255 {
        return None;
    }
    let m_prime = match pre_hash {
        None => format_message(None, message, ctx),
        Some(ph) => {
            let digest = ph.digest(message);
            format_message(Some((&ph.oid(), &digest[..ph.digest_len()])), message, ctx)
        }
    };
    sign_internal(p, sk, Message::Formatted(&m_prime), rnd)
}

pub fn format_message(pre_hash: Option<(&[u8], &[u8])>, message: &[u8], ctx: &[u8]) -> Vec<u8> {
    let ctx_len = u8::try_from(ctx.len()).unwrap();
    match pre_hash {
        None => [&[0, ctx_len][..], ctx, message].concat(),
        Some((oid, digest)) => [&[1, ctx_len][..], ctx, oid, digest].concat(),
    }
}
