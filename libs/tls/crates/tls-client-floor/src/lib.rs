#![no_std]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]
#![forbid(unsafe_code)]

extern crate alloc;

mod hash;
mod kex;
pub mod known;
mod record;
mod verify;

pub use hash::Hash;
pub use kex::{EcdhKey, KemKey};
pub use record::Key;

use tls_client::group::{Ecdh, MlKem};
use tls_client::prf::{self, PrfError, PrfProvider};
use tls_client::provider::{Provider, ProviderError};
use tls_client::suite::{Aead, HashAlg, MAX_HASH_LEN};

pub trait Entropy {
    fn fill(&self, out: &mut [u8]) -> bool;
}

pub type EntropyFn = fn(&mut [u8]) -> bool;

impl Entropy for EntropyFn {
    fn fill(&self, out: &mut [u8]) -> bool {
        self(out)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Floor<E = EntropyFn> {
    entropy: E,
}

impl<E> Floor<E> {
    #[must_use]
    pub const fn new(entropy: E) -> Self {
        Self { entropy }
    }
}

impl<E: Entropy> Provider for Floor<E> {
    type Hash = Hash;
    type RecordKey = Key;
    type Ecdh = EcdhKey;
    type Kem = KemKey;

    fn hash(&self, alg: HashAlg) -> Hash {
        Hash::new(alg)
    }

    fn hmac(&self, alg: HashAlg, key: &[u8], parts: [&[u8]; 3], out: &mut [u8; MAX_HASH_LEN]) {
        hash::hmac(alg, key, parts, out);
    }

    fn record_key(&self, aead: Aead, key: &[u8]) -> Result<Key, ProviderError> {
        Key::new(aead, key)
    }

    fn ecdh_generate(&self, group: Ecdh, public: &mut [u8]) -> Result<EcdhKey, ProviderError> {
        EcdhKey::generate(group, &self.entropy, public)
    }

    fn kem_generate(&self, params: MlKem, ek: &mut [u8]) -> Result<KemKey, ProviderError> {
        KemKey::generate(params, &self.entropy, ek)
    }

    fn fill_random(&self, out: &mut [u8]) -> Result<(), ProviderError> {
        draw(&self.entropy, out)
    }
}

fn draw<E: Entropy>(entropy: &E, out: &mut [u8]) -> Result<(), ProviderError> {
    if entropy.fill(out) {
        Ok(())
    } else {
        Err(ProviderError)
    }
}

impl<E: Entropy> PrfProvider for Floor<E> {
    fn prf(
        &self,
        alg: HashAlg,
        secret: &[u8],
        label: &[u8],
        seed: &[u8],
        out: &mut [u8],
    ) -> Result<(), PrfError> {
        prf::prf(self, alg, secret, label, seed, out)
    }
}
