use core::marker::PhantomData;

use ct_wipe::Wipe;

use crate::keccak::{Sha3_256, shake256};
use ml_kem::mlkem768 as mlkem;

pub use ml_kem::{Error, SharedSecret};

pub const DRAFT: &str = "draft-connolly-cfrg-xwing-kem-11";

pub const SEED_LEN: usize = 32;
pub const ENCAPSULATION_KEY_LEN: usize = mlkem::ENCAPSULATION_KEY_LEN + 32;
pub const CIPHERTEXT_LEN: usize = mlkem::CIPHERTEXT_LEN + 32;
pub const SHARED_SECRET_LEN: usize = 32;
pub const ENCAPSULATION_SEED_LEN: usize = 64;

const LABEL: [u8; 6] = *b"\\.//^\\";

pub const X25519_BASE: [u8; 32] = {
    let mut b = [0u8; 32];
    b[0] = 9;
    b
};

pub trait X25519 {
    fn x25519(scalar: &[u8; 32], u: &[u8; 32]) -> [u8; 32];

    fn x25519_base(scalar: &[u8; 32]) -> [u8; 32] {
        Self::x25519(scalar, &X25519_BASE)
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct FirstPartyX25519;

impl X25519 for FirstPartyX25519 {
    fn x25519(scalar: &[u8; 32], u: &[u8; 32]) -> [u8; 32] {
        x25519::x25519(scalar, u)
    }

    fn x25519_base(scalar: &[u8; 32]) -> [u8; 32] {
        x25519::x25519_base(scalar)
    }
}

pub type DecapsulationKey = DecapsulationKeyWith<FirstPartyX25519>;
pub type EncapsulationKey = EncapsulationKeyWith<FirstPartyX25519>;

pub type Ciphertext = [u8; CIPHERTEXT_LEN];

fn combiner(ss_m: &[u8; 32], ss_x: &[u8; 32], ct_x: &[u8; 32], pk_x: &[u8; 32]) -> SharedSecret {
    let mut h = Sha3_256::new();
    h.update(ss_m);
    h.update(ss_x);
    h.update(ct_x);
    h.update(pk_x);
    h.update(&LABEL);
    SharedSecret::new(h.finalize())
}

pub struct EncapsulationKeyWith<D> {
    mlkem: mlkem::EncapsulationKey,
    pk_x: [u8; 32],
    dh: PhantomData<D>,
}

impl<D> Clone for EncapsulationKeyWith<D> {
    fn clone(&self) -> Self {
        Self {
            mlkem: self.mlkem.clone(),
            pk_x: self.pk_x,
            dh: PhantomData,
        }
    }
}

impl<D: X25519> EncapsulationKeyWith<D> {
    #[expect(
        clippy::expect_used,
        reason = "Lean: `xwing_ek_from_bytes_spec` proves the two halves have their lengths"
    )]
    pub fn from_bytes(bytes: &[u8; ENCAPSULATION_KEY_LEN]) -> Result<Self, Error> {
        let (pk_m, pk_x) = bytes
            .split_first_chunk::<{ mlkem::ENCAPSULATION_KEY_LEN }>()
            .expect("layout");
        let pk_x: &[u8; 32] = pk_x.try_into().expect("layout");
        Ok(Self {
            mlkem: mlkem::EncapsulationKey::from_bytes(pk_m)?,
            pk_x: *pk_x,
            dh: PhantomData,
        })
    }

    pub fn to_bytes(&self) -> [u8; ENCAPSULATION_KEY_LEN] {
        let mut out = [0u8; ENCAPSULATION_KEY_LEN];
        let (pk_m, pk_x) = out.split_at_mut(mlkem::ENCAPSULATION_KEY_LEN);
        pk_m.copy_from_slice(self.mlkem.as_bytes());
        pk_x.copy_from_slice(&self.pk_x);
        out
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `xwing_encapsulate_derand_spec` proves every index in range"
    )]
    pub fn encapsulate_derand(
        &self,
        eseed: &[u8; ENCAPSULATION_SEED_LEN],
    ) -> (Ciphertext, SharedSecret) {
        let (m, ek_x) = eseed.as_chunks::<32>().0.split_at(1);
        let ek_x = &ek_x[0];
        let ct_x = D::x25519_base(ek_x);
        let mut ss_x = D::x25519(ek_x, &self.pk_x);
        let (ct_m, ss_m) = self.mlkem.encapsulate_derand(&m[0]);
        let ss = combiner(ss_m.as_bytes(), &ss_x, &ct_x, &self.pk_x);
        ss_x.wipe();
        let mut out = [0u8; CIPHERTEXT_LEN];
        let (out_m, out_x) = out.split_at_mut(mlkem::CIPHERTEXT_LEN);
        out_m.copy_from_slice(&ct_m);
        out_x.copy_from_slice(&ct_x);
        (out, ss)
    }
}

pub struct DecapsulationKeyWith<D> {
    seed: [u8; SEED_LEN],
    mlkem: mlkem::DecapsulationKey,
    sk_x: [u8; 32],
    pk_x: [u8; 32],
    dh: PhantomData<D>,
}

impl<D> Clone for DecapsulationKeyWith<D> {
    fn clone(&self) -> Self {
        Self {
            seed: self.seed,
            mlkem: self.mlkem.clone(),
            sk_x: self.sk_x,
            pk_x: self.pk_x,
            dh: PhantomData,
        }
    }
}

impl<D> Drop for DecapsulationKeyWith<D> {
    fn drop(&mut self) {
        self.seed.wipe();
        self.sk_x.wipe();
    }
}

impl<D: X25519> DecapsulationKeyWith<D> {
    #[expect(
        clippy::expect_used,
        reason = "Lean: `xwing_from_seed_spec` proves the two seeds have their lengths"
    )]
    pub fn from_seed(seed: &[u8; SEED_LEN]) -> Self {
        let mut expanded = [0u8; 96];
        shake256(seed, &mut expanded);
        let (mlkem_seed, sk_x) = expanded.split_first_chunk::<64>().expect("96 bytes");
        let sk_x: [u8; 32] = sk_x.try_into().expect("96 bytes");
        let mlkem = mlkem::DecapsulationKey::from_seed(mlkem_seed);
        let pk_x = D::x25519_base(&sk_x);
        expanded.wipe();
        Self {
            seed: *seed,
            mlkem,
            sk_x,
            pk_x,
            dh: PhantomData,
        }
    }

    pub const fn seed(&self) -> &[u8; SEED_LEN] {
        &self.seed
    }

    pub fn encapsulation_key(&self) -> EncapsulationKeyWith<D> {
        EncapsulationKeyWith {
            mlkem: self.mlkem.encapsulation_key().clone(),
            pk_x: self.pk_x,
            dh: PhantomData,
        }
    }

    pub fn encapsulation_key_bytes(&self) -> [u8; ENCAPSULATION_KEY_LEN] {
        let mut out = [0u8; ENCAPSULATION_KEY_LEN];
        let (pk_m, pk_x) = out.split_at_mut(mlkem::ENCAPSULATION_KEY_LEN);
        pk_m.copy_from_slice(self.mlkem.encapsulation_key().as_bytes());
        pk_x.copy_from_slice(&self.pk_x);
        out
    }

    #[expect(
        clippy::expect_used,
        reason = "Lean: `xwing_decapsulate_spec` proves the two halves have their lengths"
    )]
    pub fn decapsulate(&self, ct: &Ciphertext) -> SharedSecret {
        let (ct_m, ct_x) = ct
            .split_first_chunk::<{ mlkem::CIPHERTEXT_LEN }>()
            .expect("layout");
        let ct_x: &[u8; 32] = ct_x.try_into().expect("layout");
        let ss_m = self.mlkem.decapsulate(ct_m);
        let mut ss_x = D::x25519(&self.sk_x, ct_x);
        let ss = combiner(ss_m.as_bytes(), &ss_x, ct_x, &self.pk_x);
        ss_x.wipe();
        ss
    }
}
