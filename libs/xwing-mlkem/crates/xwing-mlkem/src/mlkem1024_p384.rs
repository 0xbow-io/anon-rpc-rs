use ct_wipe::Wipe;
use ecc_p384::Scalar;
use ecc_p384::hybrid::{
    GENERATOR, NELEM, NSEED, NSS, element_to_shared_secret, exp, exp_batch, random_scalar,
};

use crate::keccak::{Sha3_256, shake256};
use ml_kem::mlkem1024;

pub use ml_kem::SharedSecret;

pub const LABEL: [u8; 14] = *b"MLKEM1024-P384";

pub const SEED_LEN: usize = 32;
pub const ENCAPSULATION_KEY_LEN: usize = mlkem1024::ENCAPSULATION_KEY_LEN + NELEM;
pub const CIPHERTEXT_LEN: usize = mlkem1024::CIPHERTEXT_LEN + NELEM;
pub const SHARED_SECRET_LEN: usize = 32;
pub const RANDOMNESS_LEN: usize = PQ_RANDOMNESS_LEN + NSEED;

const PQ_RANDOMNESS_LEN: usize = 32;
const PRG_LEN: usize = mlkem1024::SEED_LEN + NSEED;

const _: () = assert!(ENCAPSULATION_KEY_LEN == 1665);
const _: () = assert!(CIPHERTEXT_LEN == 1665);
const _: () = assert!(RANDOMNESS_LEN == 80);

pub type Ciphertext = [u8; CIPHERTEXT_LEN];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidEncapsulationKey,
    InvalidCiphertext,
    RejectionSamplingFailed,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidEncapsulationKey => "MLKEM1024-P384 encapsulation key is invalid",
            Self::InvalidCiphertext => "MLKEM1024-P384 ciphertext's P-384 element is invalid",
            Self::RejectionSamplingFailed => "the P-384 scalar seed is not a valid scalar",
        })
    }
}

impl core::error::Error for Error {}

fn shared_point(element: &[u8; NELEM], scalar: &Scalar) -> Result<[u8; NSS], Error> {
    let mut point = exp(element, scalar).map_err(|_| Error::InvalidCiphertext)?;
    let x = x_coordinate(&point);
    point.wipe();
    Ok(x)
}

#[expect(
    clippy::expect_used,
    reason = "Lean: `x_coordinate_spec` proves the element holds its x-coordinate"
)]
fn x_coordinate(point: &[u8; NELEM]) -> [u8; NSS] {
    *point[1..]
        .first_chunk::<NSS>()
        .expect("an element holds its x-coordinate")
}

#[expect(
    clippy::expect_used,
    reason = "Lean: `split_ciphertext_spec` proves the two halves have their lengths"
)]
fn split_ciphertext(ct: &Ciphertext) -> (&mlkem1024::Ciphertext, &[u8; NELEM]) {
    let (ct_pq, ct_t) = ct
        .split_first_chunk::<{ mlkem1024::CIPHERTEXT_LEN }>()
        .expect("layout");
    (ct_pq, ct_t.try_into().expect("layout"))
}

fn combiner(
    ss_pq: &SharedSecret,
    ss_t: &[u8; NSS],
    ct_t: &[u8; NELEM],
    ek_t: &[u8; NELEM],
) -> SharedSecret {
    let mut kdf = Sha3_256::new();
    kdf.update(ss_pq.as_bytes());
    kdf.update(ss_t);
    kdf.update(ct_t);
    kdf.update(ek_t);
    kdf.update(&LABEL);
    SharedSecret::new(kdf.finalize())
}

fn wipe_scalar(scalar: &mut Scalar) {
    *scalar = Scalar::ZERO;
    ct_wipe::barrier(scalar);
}

#[derive(Clone)]
pub struct EncapsulationKey {
    pq: mlkem1024::EncapsulationKey,
    ek_t: [u8; NELEM],
}

impl EncapsulationKey {
    #[expect(
        clippy::expect_used,
        reason = "Lean: `p384_from_bytes_spec` proves the two halves have their lengths"
    )]
    pub fn from_bytes(bytes: &[u8; ENCAPSULATION_KEY_LEN]) -> Result<Self, Error> {
        let (ek_pq, ek_t) = bytes
            .split_first_chunk::<{ mlkem1024::ENCAPSULATION_KEY_LEN }>()
            .expect("layout");
        let ek_t: &[u8; NELEM] = ek_t.try_into().expect("layout");
        if element_to_shared_secret(ek_t).is_err() {
            return Err(Error::InvalidEncapsulationKey);
        }
        let pq = mlkem1024::EncapsulationKey::from_bytes(ek_pq)
            .map_err(|_| Error::InvalidEncapsulationKey)?;
        Ok(Self { pq, ek_t: *ek_t })
    }

    pub fn to_bytes(&self) -> [u8; ENCAPSULATION_KEY_LEN] {
        let mut out = [0u8; ENCAPSULATION_KEY_LEN];
        let (ek_pq, ek_t) = out.split_at_mut(mlkem1024::ENCAPSULATION_KEY_LEN);
        ek_pq.copy_from_slice(self.pq.as_bytes());
        ek_t.copy_from_slice(&self.ek_t);
        out
    }

    #[expect(
        clippy::expect_used,
        reason = "Lean: `p384_encapsulate_derand_spec` proves no step here panics"
    )]
    pub fn encapsulate_derand(
        &self,
        randomness: &[u8; RANDOMNESS_LEN],
    ) -> Result<(Ciphertext, SharedSecret), Error> {
        let (m, seed_e) = randomness
            .split_first_chunk::<PQ_RANDOMNESS_LEN>()
            .expect("layout");
        let mut sk_e = random_scalar(seed_e).map_err(|_| Error::RejectionSamplingFailed)?;
        let ct_t = exp(&GENERATOR, &sk_e).expect("a scalar in [1, n - 1] times G is finite");
        let ss_t = shared_point(&self.ek_t, &sk_e).expect("ek_T was decoded on the curve");
        wipe_scalar(&mut sk_e);
        let (ct_pq, ss_pq) = self.pq.encapsulate_derand(m);
        let mut ss_t = ss_t;
        let ss = combiner(&ss_pq, &ss_t, &ct_t, &self.ek_t);
        ss_t.wipe();
        let mut ct = [0u8; CIPHERTEXT_LEN];
        let (out_pq, out_t) = ct.split_at_mut(mlkem1024::CIPHERTEXT_LEN);
        out_pq.copy_from_slice(&ct_pq);
        out_t.copy_from_slice(&ct_t);
        Ok((ct, ss))
    }
}

pub struct DecapsulationKey {
    seed: [u8; SEED_LEN],
    pq: mlkem1024::DecapsulationKey,
    dk_t: Scalar,
    ek_t: [u8; NELEM],
}

impl Clone for DecapsulationKey {
    fn clone(&self) -> Self {
        Self {
            seed: self.seed,
            pq: self.pq.clone(),
            dk_t: self.dk_t,
            ek_t: self.ek_t,
        }
    }
}

impl Drop for DecapsulationKey {
    fn drop(&mut self) {
        self.seed.wipe();
        wipe_scalar(&mut self.dk_t);
    }
}

impl DecapsulationKey {
    #[expect(
        clippy::expect_used,
        reason = "Lean: `p384_from_seed_spec` proves the seeds have their lengths and the scalar is in range"
    )]
    pub fn from_seed(seed: &[u8; SEED_LEN]) -> Result<Self, Error> {
        let mut expanded = [0u8; PRG_LEN];
        shake256(seed, &mut expanded);
        let (seed_pq, seed_t) = expanded
            .split_first_chunk::<{ mlkem1024::SEED_LEN }>()
            .expect("layout");
        let scalar = random_scalar(seed_t);
        let pq = mlkem1024::DecapsulationKey::from_seed(seed_pq);
        expanded.wipe();
        let dk_t = scalar.map_err(|_| Error::RejectionSamplingFailed)?;
        let ek_t = exp(&GENERATOR, &dk_t).expect("a scalar in [1, n - 1] times G is finite");
        Ok(Self {
            seed: *seed,
            pq,
            dk_t,
            ek_t,
        })
    }

    pub const fn seed(&self) -> &[u8; SEED_LEN] {
        &self.seed
    }

    pub fn encapsulation_key(&self) -> EncapsulationKey {
        EncapsulationKey {
            pq: self.pq.encapsulation_key().clone(),
            ek_t: self.ek_t,
        }
    }

    pub fn encapsulation_key_bytes(&self) -> [u8; ENCAPSULATION_KEY_LEN] {
        let mut out = [0u8; ENCAPSULATION_KEY_LEN];
        let (ek_pq, ek_t) = out.split_at_mut(mlkem1024::ENCAPSULATION_KEY_LEN);
        ek_pq.copy_from_slice(self.pq.encapsulation_key().as_bytes());
        ek_t.copy_from_slice(&self.ek_t);
        out
    }

    pub fn decapsulate(&self, ct: &Ciphertext) -> Result<SharedSecret, Error> {
        let (ct_pq, ct_t) = split_ciphertext(ct);
        let mut ss_t = shared_point(ct_t, &self.dk_t)?;
        let ss_pq = self.pq.decapsulate(ct_pq);
        let ss = combiner(&ss_pq, &ss_t, ct_t, &self.ek_t);
        ss_t.wipe();
        Ok(ss)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `p384_decapsulate_batch_spec` proves every index in range"
    )]
    pub fn decapsulate_batch<const B: usize>(
        &self,
        cts: &[Ciphertext; B],
    ) -> [Result<SharedSecret, Error>; B] {
        let mut elements = [[0u8; NELEM]; B];
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `B`.
        while i < B {
            elements[i] = *split_ciphertext(&cts[i]).1;
            i += 1;
        }
        let mut points = exp_batch(&elements, &self.dk_t);
        let mut out = core::array::from_fn(|_| Err(Error::InvalidCiphertext));
        let mut i = 0;
        // Bound: `i` rises by one each pass to the constant `B`.
        while i < B {
            if let Ok(point) = &mut points[i] {
                let (ct_pq, ct_t) = split_ciphertext(&cts[i]);
                let mut ss_t = x_coordinate(point);
                point.wipe();
                let ss_pq = self.pq.decapsulate(ct_pq);
                out[i] = Ok(combiner(&ss_pq, &ss_t, ct_t, &self.ek_t));
                ss_t.wipe();
            }
            i += 1;
        }
        out
    }
}
