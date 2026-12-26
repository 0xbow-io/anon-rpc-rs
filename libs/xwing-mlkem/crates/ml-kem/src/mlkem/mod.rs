use ct_choice::{Choice, CtSelect};
use ct_wipe::Wipe;

use crate::keccak::{Sha3_512, Shake256, sha3_256};

mod encode;
mod poly;
mod sample;

use encode::{
    POLY_BYTES, POLY_BYTES_4, POLY_BYTES_5, POLY_BYTES_10, POLY_BYTES_11, compress1, compress4,
    compress4_secret, compress5, compress5_secret, compress10, compress10_secret, compress11,
    decode12_at, decompress1, decompress4, decompress5, decompress10, decompress11, encode12_at,
};
use poly::{Poly, add_assign, basemul_acc, invntt_tomont, ntt, reduce, sub_from, to_mont};

pub const SHARED_SECRET_LEN: usize = 32;
pub const SEED_LEN: usize = 64;

const fn is_supported(k: usize) -> bool {
    k == 3 || k == 4
}

const fn poly_bytes_du(k: usize) -> usize {
    if k == 4 { POLY_BYTES_11 } else { POLY_BYTES_10 }
}

const fn poly_bytes_dv(k: usize) -> usize {
    if k == 4 { POLY_BYTES_5 } else { POLY_BYTES_4 }
}

pub const fn encapsulation_key_len(k: usize) -> usize {
    POLY_BYTES * k + 32
}

pub const fn decapsulation_key_len(k: usize) -> usize {
    2 * POLY_BYTES * k + 96
}

pub const fn ciphertext_len(k: usize) -> usize {
    poly_bytes_du(k) * k + poly_bytes_dv(k)
}

fn assert_parameters<const K: usize, const EK: usize, const CT: usize>() {
    assert!(is_supported(K), "ML-KEM rank must be 3 or 4");
    assert!(
        EK == encapsulation_key_len(K),
        "EK is the rank's key length"
    );
    assert!(
        CT == ciphertext_len(K),
        "CT is the rank's ciphertext length"
    );
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidEncapsulationKey,
    InvalidDecapsulationKey,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidEncapsulationKey => "ML-KEM encapsulation key fails the modulus check",
            Self::InvalidDecapsulationKey => "ML-KEM decapsulation key fails the hash check",
        })
    }
}

impl core::error::Error for Error {}

#[derive(Clone)]
pub struct SharedSecret(pub(crate) [u8; SHARED_SECRET_LEN]);

impl SharedSecret {
    #[inline]
    pub const fn new(bytes: [u8; SHARED_SECRET_LEN]) -> Self {
        Self(bytes)
    }

    pub const fn as_bytes(&self) -> &[u8; SHARED_SECRET_LEN] {
        &self.0
    }
}

impl Drop for SharedSecret {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

#[derive(Clone)]
pub(crate) struct EncapsulationKey<const K: usize, const EK: usize, const CT: usize> {
    bytes: [u8; EK],
    t_hat: [Poly; K],
    a_t: [[Poly; K]; K],
    h: [u8; 32],
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `expand_a_t_spec` proves every index in range"
)]
fn expand_a_t<const K: usize>(rho: &[u8; 32]) -> [[Poly; K]; K] {
    let mut a_t = [[Poly::ZERO; K]; K];
    let entries = K * K;
    let mut n = 0;
    // Bound: `n` rises by two each pass to the `K * K` entries of the matrix.
    while n + 1 < entries {
        let pair = [
            (index(n / K), index(n % K)),
            (index((n + 1) / K), index((n + 1) % K)),
        ];
        let polys = sample::sample_ntt_x2(rho, pair);
        a_t[n / K][n % K] = polys[0];
        a_t[(n + 1) / K][(n + 1) % K] = polys[1];
        n += 2;
    }
    if n < entries {
        a_t[n / K][n % K] = sample::sample_ntt(rho, index(n / K), index(n % K));
    }
    a_t
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `split_g_spec` proves every index in range"
)]
fn split_g(out: &[u8; 64]) -> (&[u8; 32], &[u8; 32]) {
    let (lo, hi) = out.as_chunks::<32>().0.split_at(1);
    (&lo[0], &hi[0])
}

#[expect(clippy::cast_possible_truncation, reason = "indices are below k <= 4")]
const fn index(i: usize) -> u8 {
    i as u8
}

impl<const K: usize, const EK: usize, const CT: usize> EncapsulationKey<K, EK, CT> {
    pub(crate) fn check(bytes: &[u8; EK]) -> Result<(), Error> {
        assert_parameters::<K, EK, CT>();
        if encode::is_reduced12::<EK>(bytes, K * POLY_BYTES) {
            Ok(())
        } else {
            Err(Error::InvalidEncapsulationKey)
        }
    }

    pub(crate) fn expand(bytes: &[u8; EK]) -> Self {
        let rho = Self::rho_of(bytes);
        Self::with_matrix(bytes, expand_a_t::<K>(&rho))
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `with_matrix_spec` proves every index in range"
    )]
    fn with_matrix(bytes: &[u8; EK], a_t: [[Poly; K]; K]) -> Self {
        assert_parameters::<K, EK, CT>();
        let mut t_hat = [Poly::ZERO; K];
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `K`.
        while i < K {
            t_hat[i] = decode12_at(bytes, i * POLY_BYTES);
            i += 1;
        }
        Self {
            bytes: *bytes,
            t_hat,
            a_t,
            h: sha3_256(bytes),
        }
    }

    #[expect(
        clippy::expect_used,
        reason = "Lean: `rho_of_spec` proves the key holds its last 32 bytes"
    )]
    fn rho_of(bytes: &[u8; EK]) -> [u8; 32] {
        *bytes.last_chunk::<32>().expect("the key ends with rho")
    }

    pub(crate) const fn as_bytes(&self) -> &[u8; EK] {
        &self.bytes
    }

    pub(crate) fn encapsulate_derand(&self, m: &[u8; 32]) -> ([u8; CT], SharedSecret) {
        let mut hash_g = Sha3_512::new();
        hash_g.update(m);
        hash_g.update(&self.h);
        let mut key_and_coins = hash_g.finalize();
        let (key, coins) = split_g(&key_and_coins);
        let mut ct = [0u8; CT];
        self.encrypt::<false>(m, coins, &mut ct);
        let ss = SharedSecret(*key);
        key_and_coins.wipe();
        (ct, ss)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `encrypt_spec` proves every index in range"
    )]
    fn encrypt<const SECRET: bool>(&self, msg: &[u8; 32], coins: &[u8; 32], ct: &mut [u8; CT]) {
        let mut noise = [[Poly::ZERO; K]; 2];
        sample::noise_vectors(coins, &mut noise);
        let mut e2 = Poly::ZERO;
        sample::prf_cbd2(coins, sample::nonce_byte(2 * K), &mut e2);
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `K`.
        while i < K {
            ntt(&mut noise[0][i]);
            reduce(&mut noise[0][i]);
            i += 1;
        }
        let mut acc = Poly::ZERO;
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `K`.
        while i < K {
            basemul_acc(&mut acc, &self.a_t[i], &noise[0]);
            invntt_tomont(&mut acc);
            add_assign(&mut acc, &noise[1][i]);
            reduce(&mut acc);
            compress_du::<K, CT, SECRET>(&acc, ct, i * poly_bytes_du(K));
            i += 1;
        }
        basemul_acc(&mut acc, &self.t_hat, &noise[0]);
        invntt_tomont(&mut acc);
        add_assign(&mut acc, &e2);
        let mut mu = decompress1(msg);
        add_assign(&mut acc, &mu);
        reduce(&mut acc);
        compress_dv::<K, CT, SECRET>(&acc, ct, K * poly_bytes_du(K));
        noise.wipe();
        e2.wipe();
        acc.wipe();
        mu.wipe();
    }
}

#[expect(
    clippy::expect_used,
    reason = "Lean: `sub_spec` proves the window has its length"
)]
fn sub<const L: usize, const M: usize>(a: &[u8; L], at: usize) -> &[u8; M] {
    a[at..at + M]
        .try_into()
        .expect("a polynomial lies inside its array")
}

#[expect(
    clippy::unreachable,
    reason = "Lean: `sub_mut_spec` proves the window has its length"
)]
fn sub_mut<const L: usize, const M: usize>(a: &mut [u8; L], at: usize) -> &mut [u8; M] {
    match <&mut [u8; M]>::try_from(&mut a[at..at + M]) {
        Ok(window) => window,
        Err(_) => unreachable!("a polynomial lies inside its array"),
    }
}

fn compress_du<const K: usize, const L: usize, const SECRET: bool>(
    p: &Poly,
    ct: &mut [u8; L],
    at: usize,
) {
    if K == 4 {
        compress11(p, sub_mut(ct, at));
    } else if SECRET {
        compress10_secret(p, sub_mut(ct, at));
    } else {
        compress10(p, sub_mut(ct, at));
    }
}

fn decompress_du<const K: usize, const L: usize>(ct: &[u8; L], at: usize) -> Poly {
    if K == 4 {
        decompress11(sub(ct, at))
    } else {
        decompress10(sub(ct, at))
    }
}

fn compress_dv<const K: usize, const L: usize, const SECRET: bool>(
    p: &Poly,
    ct: &mut [u8; L],
    at: usize,
) {
    match (K == 4, SECRET) {
        (true, false) => compress5(p, sub_mut(ct, at)),
        (true, true) => compress5_secret(p, sub_mut(ct, at)),
        (false, false) => compress4(p, sub_mut(ct, at)),
        (false, true) => compress4_secret(p, sub_mut(ct, at)),
    }
}

fn decompress_dv<const K: usize, const L: usize>(ct: &[u8; L], at: usize) -> Poly {
    if K == 4 {
        decompress5(sub(ct, at))
    } else {
        decompress4(sub(ct, at))
    }
}

pub(crate) trait Wrapper<T> {
    fn wrap(inner: T) -> Self;
    fn inner(&self) -> &T;
}

#[derive(Clone)]
pub(crate) struct DecapsulationKey<
    const K: usize,
    const EK: usize,
    const CT: usize,
    const DK: usize,
    E,
> {
    s_hat: [Poly; K],
    ek: E,
    z: [u8; 32],
}

impl<const K: usize, const EK: usize, const CT: usize, const DK: usize, E> Drop
    for DecapsulationKey<K, EK, CT, DK, E>
{
    fn drop(&mut self) {
        self.s_hat.wipe();
        self.z.wipe();
    }
}

impl<const K: usize, const EK: usize, const CT: usize, const DK: usize, E>
    DecapsulationKey<K, EK, CT, DK, E>
where
    E: Wrapper<EncapsulationKey<K, EK, CT>>,
{
    fn assert_parameters() {
        assert_parameters::<K, EK, CT>();
        assert!(
            DK == decapsulation_key_len(K),
            "DK is the rank's key length"
        );
    }

    #[expect(
        clippy::expect_used,
        clippy::indexing_slicing,
        reason = "Lean: `from_seed_spec` proves every index in range and that the seed splits in half"
    )]
    pub(crate) fn from_seed(seed: &[u8; SEED_LEN]) -> Self {
        Self::assert_parameters();
        let (d, z) = seed.split_at(32);
        let mut hash_g = Sha3_512::new();
        hash_g.update(d);
        hash_g.update(&[index(K)]);
        let mut rho_sigma = hash_g.finalize();
        let (rho, sigma) = split_g(&rho_sigma);

        let a_t = expand_a_t::<K>(rho);
        let mut noise = [[Poly::ZERO; K]; 2];
        sample::noise_vectors(sigma, &mut noise);
        let mut index = 0;
        // Bound: `index` rises by one each pass to the constant `2 * K`.
        while index < 2 * K {
            let poly = &mut noise[index / K][index % K];
            ntt(poly);
            reduce(poly);
            index += 1;
        }
        let mut ek = [0u8; EK];
        let mut row_index = 0;
        // Bound: `row_index` rises by one each pass to the constant `K`.
        while row_index < K {
            let mut row = [Poly::ZERO; K];
            let mut column = 0;
            // Bound: `column` rises by one each pass to the constant `K`.
            while column < K {
                row[column] = a_t[column][row_index];
                column += 1;
            }
            let mut t_i = Poly::ZERO;
            basemul_acc(&mut t_i, &row, &noise[0]);
            to_mont(&mut t_i);
            add_assign(&mut t_i, &noise[1][row_index]);
            reduce(&mut t_i);
            encode12_at(&t_i, &mut ek, row_index * POLY_BYTES);
            row_index += 1;
        }
        let mut byte = 0;
        // Bound: `byte` rises by one each pass to the constant `32`.
        while byte < 32 {
            ek[K * POLY_BYTES + byte] = rho[byte];
            byte += 1;
        }
        rho_sigma.wipe();
        noise[1].wipe();
        Self {
            s_hat: core::mem::replace(&mut noise[0], [Poly::ZERO; K]),
            ek: E::wrap(EncapsulationKey::with_matrix(&ek, a_t)),
            z: z.try_into().expect("the seed is 64 bytes"),
        }
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `from_bytes_spec` proves every index in range"
    )]
    pub(crate) fn from_bytes(bytes: &[u8; DK]) -> Result<Self, Error> {
        Self::assert_parameters();
        let ek_at = POLY_BYTES * K;
        let ek: &[u8; EK] = sub(bytes, ek_at);
        let h: &[u8; 32] = sub(bytes, ek_at + EK);
        if sha3_256(ek) != *h {
            return Err(Error::InvalidDecapsulationKey);
        }
        let mut s_hat = [Poly::ZERO; K];
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `K`.
        while i < K {
            s_hat[i] = decode12_at(bytes, i * POLY_BYTES);
            i += 1;
        }
        Ok(Self {
            s_hat,
            ek: E::wrap(EncapsulationKey::expand(sub(bytes, ek_at))),
            z: *sub(bytes, ek_at + EK + 32),
        })
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `to_bytes_spec` proves every index in range"
    )]
    pub(crate) fn to_bytes(&self) -> [u8; DK] {
        let ek = self.ek.inner();
        let mut out = [0u8; DK];
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `K`.
        while i < K {
            let mut s = self.s_hat[i];
            reduce(&mut s);
            encode12_at(&s, &mut out, i * POLY_BYTES);
            s.wipe();
            i += 1;
        }
        copy_into(&mut out, POLY_BYTES * K, &ek.bytes);
        copy_into(&mut out, POLY_BYTES * K + EK, &ek.h);
        copy_into(&mut out, POLY_BYTES * K + EK + 32, &self.z);
        out
    }

    pub(crate) const fn encapsulation_key(&self) -> &E {
        &self.ek
    }

    pub(crate) fn decapsulate(&self, ct: &[u8; CT]) -> SharedSecret {
        let ek = self.ek.inner();
        let mut msg = self.decrypt(ct);
        let mut hash_g = Sha3_512::new();
        hash_g.update(&msg);
        hash_g.update(&ek.h);
        let mut key_and_coins = hash_g.finalize();
        let (key, coins) = split_g(&key_and_coins);

        let mut hash_j = Shake256::new();
        hash_j.update(&self.z);
        hash_j.update(ct);
        let mut shared = [0u8; 32];
        hash_j.finalize().squeeze(&mut shared);

        let mut reencrypted = [0u8; CT];
        ek.encrypt::<true>(&msg, coins, &mut reencrypted);
        let equal = Choice::from_zero(word_difference(&reencrypted, ct));
        shared.ct_assign(key, equal);
        let ss = SharedSecret(shared);
        msg.wipe();
        key_and_coins.wipe();
        shared.wipe();
        reencrypted.wipe();
        ss
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `decrypt_spec` proves every index in range"
    )]
    fn decrypt(&self, ct: &[u8; CT]) -> [u8; 32] {
        let mut u_hat = [Poly::ZERO; K];
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `K`.
        while i < K {
            u_hat[i] = decompress_du::<K, CT>(ct, i * poly_bytes_du(K));
            ntt(&mut u_hat[i]);
            reduce(&mut u_hat[i]);
            i += 1;
        }
        let mut w = Poly::ZERO;
        basemul_acc(&mut w, &self.s_hat, &u_hat);
        invntt_tomont(&mut w);
        let v = decompress_dv::<K, CT>(ct, K * poly_bytes_du(K));
        sub_from(&mut w, &v);
        reduce(&mut w);
        let mut msg = [0u8; 32];
        compress1(&w, &mut msg);
        w.wipe();
        msg
    }
}

fn copy_into<const L: usize, const M: usize>(out: &mut [u8; L], at: usize, src: &[u8; M]) {
    out[at..at + M].copy_from_slice(src);
}

fn word_difference<const L: usize>(a: &[u8; L], b: &[u8; L]) -> u64 {
    assert!(L.is_multiple_of(8), "ciphertexts are whole words");
    let mut difference = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass to the `L / 8` words of the arrays.
    while i < L / 8 {
        difference = opaque(difference | (word_at(a, i) ^ word_at(b, i)));
        i += 1;
    }
    difference
}

#[inline]
fn opaque(word: u64) -> u64 {
    #[cfg(target_arch = "aarch64")]
    {
        ct_choice::hide(word)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        word
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `word_at_spec` proves every index in range"
)]
fn word_at<const L: usize>(a: &[u8; L], i: usize) -> u64 {
    u64::from_le_bytes([
        a[8 * i],
        a[8 * i + 1],
        a[8 * i + 2],
        a[8 * i + 3],
        a[8 * i + 4],
        a[8 * i + 5],
        a[8 * i + 6],
        a[8 * i + 7],
    ])
}

macro_rules! parameter_set {
    ($name:literal, $k:literal) => {
        use crate::mlkem;

        pub use crate::mlkem::{Error, SEED_LEN, SHARED_SECRET_LEN, SharedSecret};

        const K: usize = $k;

        pub const ENCAPSULATION_KEY_LEN: usize = mlkem::encapsulation_key_len(K);
        pub const DECAPSULATION_KEY_LEN: usize = mlkem::decapsulation_key_len(K);
        pub const CIPHERTEXT_LEN: usize = mlkem::ciphertext_len(K);

        #[doc = concat!("An ", $name, " ciphertext.")]
        pub type Ciphertext = [u8; CIPHERTEXT_LEN];

        type Inner = mlkem::EncapsulationKey<K, ENCAPSULATION_KEY_LEN, CIPHERTEXT_LEN>;
        type Expanded = mlkem::DecapsulationKey<
            K,
            ENCAPSULATION_KEY_LEN,
            CIPHERTEXT_LEN,
            DECAPSULATION_KEY_LEN,
            EncapsulationKey,
        >;

        #[doc = concat!("An ", $name, " encapsulation key that passed the modulus check, with")]
        #[derive(Clone)]
        pub struct EncapsulationKey(Inner);

        impl mlkem::Wrapper<Inner> for EncapsulationKey {
            fn wrap(inner: Inner) -> Self {
                Self(inner)
            }

            fn inner(&self) -> &Inner {
                &self.0
            }
        }

        impl EncapsulationKey {
            pub fn from_bytes(bytes: &[u8; ENCAPSULATION_KEY_LEN]) -> Result<Self, Error> {
                Inner::check(bytes)?;
                Ok(Self(Inner::expand(bytes)))
            }

            pub const fn as_bytes(&self) -> &[u8; ENCAPSULATION_KEY_LEN] {
                self.0.as_bytes()
            }

            pub fn encapsulate_derand(&self, m: &[u8; 32]) -> (Ciphertext, SharedSecret) {
                self.0.encapsulate_derand(m)
            }
        }

        #[doc = concat!("An expanded ", $name, " decapsulation key: the secret vector ŝ and")]
        #[derive(Clone)]
        pub struct DecapsulationKey(Expanded);

        impl DecapsulationKey {
            pub fn from_seed(seed: &[u8; SEED_LEN]) -> Self {
                Self(Expanded::from_seed(seed))
            }

            pub fn from_bytes(bytes: &[u8; DECAPSULATION_KEY_LEN]) -> Result<Self, Error> {
                Expanded::from_bytes(bytes).map(Self)
            }

            pub fn to_bytes(&self) -> [u8; DECAPSULATION_KEY_LEN] {
                self.0.to_bytes()
            }

            pub const fn encapsulation_key(&self) -> &EncapsulationKey {
                self.0.encapsulation_key()
            }

            pub fn decapsulate(&self, ct: &Ciphertext) -> SharedSecret {
                self.0.decapsulate(ct)
            }
        }
    };
}

pub(crate) use parameter_set;
