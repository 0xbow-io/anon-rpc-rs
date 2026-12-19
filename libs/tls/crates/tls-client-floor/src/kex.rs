use alloc::boxed::Box;

use ct_wipe::Wipe;
use ml_kem::{mlkem768, mlkem1024};
use tls_client::group::{Ecdh, MlKem};
use tls_client::provider::{EcdhSecret, KemSecret, ProviderError};

use crate::{Entropy, draw};

pub const MAX_SCALAR_DRAWS: usize = 4;

const X25519_LEN: usize = 32;
const P256_SHARE: usize = 65;
const P384_SHARE: usize = 97;
const UNCOMPRESSED: u8 = 4;

pub enum EcdhKey {
    X25519([u8; X25519_LEN]),
    P256(ecc_p256::SecretKey),
    P384(ecc_p384::SecretKey),
}

impl Drop for EcdhKey {
    fn drop(&mut self) {
        if let Self::X25519(k) = self {
            k.wipe();
        }
    }
}

impl EcdhKey {
    pub fn from_private(group: Ecdh, private: &[u8]) -> Result<Self, ProviderError> {
        match group {
            Ecdh::X25519 => Ok(Self::X25519(private.try_into().map_err(|_| ProviderError)?)),
            Ecdh::P256 => {
                let b = private.try_into().map_err(|_| ProviderError)?;
                let k = ecc_p256::SecretKey::from_bytes(b).map_err(|_| ProviderError)?;
                Ok(Self::P256(k))
            }
            Ecdh::P384 => {
                let b = private.try_into().map_err(|_| ProviderError)?;
                let k = ecc_p384::SecretKey::from_bytes(b).map_err(|_| ProviderError)?;
                Ok(Self::P384(k))
            }
        }
    }

    pub fn public(&self, out: &mut [u8]) -> Result<usize, ProviderError> {
        match self {
            Self::X25519(k) => put(&x25519::x25519_base(k), out),
            Self::P256(k) => put(&k.public_key().point().to_uncompressed(), out),
            Self::P384(k) => put(&k.public_key().point().to_uncompressed(), out),
        }
    }

    pub(crate) fn generate<E: Entropy>(
        group: Ecdh,
        entropy: &E,
        public: &mut [u8],
    ) -> Result<Self, ProviderError> {
        let key = match group {
            Ecdh::X25519 => {
                let mut k = [0u8; X25519_LEN];
                draw(entropy, &mut k)?;
                Self::X25519(k)
            }
            Ecdh::P256 => Self::P256(scalar(entropy)?),
            Ecdh::P384 => Self::P384(scalar(entropy)?),
        };
        if key.public(public)? != public.len() {
            return Err(ProviderError);
        }
        Ok(key)
    }
}

trait Scalar<const N: usize>: Sized {
    fn parse(octets: &[u8; N]) -> Option<Self>;
}

impl Scalar<32> for ecc_p256::SecretKey {
    fn parse(octets: &[u8; 32]) -> Option<Self> {
        Self::from_bytes(octets).ok()
    }
}

impl Scalar<48> for ecc_p384::SecretKey {
    fn parse(octets: &[u8; 48]) -> Option<Self> {
        Self::from_bytes(octets).ok()
    }
}

fn scalar<const N: usize, K: Scalar<N>, E: Entropy>(entropy: &E) -> Result<K, ProviderError> {
    let mut b = [0u8; N];
    let mut draws = 0;
    let found = loop {
        if draws == MAX_SCALAR_DRAWS {
            break None;
        }
        draws += 1;
        draw(entropy, &mut b)?;
        if let Some(k) = K::parse(&b) {
            break Some(k);
        }
    };
    b.wipe();
    found.ok_or(ProviderError)
}

fn put(value: &[u8], out: &mut [u8]) -> Result<usize, ProviderError> {
    let Some(front) = out.get_mut(..value.len()) else {
        return Err(ProviderError);
    };
    front.copy_from_slice(value);
    Ok(value.len())
}

impl EcdhSecret for EcdhKey {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `p256_rep` and `p384_rep` prove every index in range"
    )]
    fn agree(self, peer: &[u8], out: &mut [u8]) -> Result<usize, ProviderError> {
        match &self {
            Self::X25519(k) => {
                let u: &[u8; X25519_LEN] = peer.try_into().map_err(|_| ProviderError)?;
                let mut z = x25519::x25519(k, u);
                let refused = tls_client::schedule::ct_equal(&z, &[0; X25519_LEN]);
                let n = if refused {
                    Err(ProviderError)
                } else {
                    put(&z, out)
                };
                z.wipe();
                n
            }
            Self::P256(k) => {
                if peer.len() != P256_SHARE || peer[0] != UNCOMPRESSED {
                    return Err(ProviderError);
                }
                let q = ecc_p256::PublicKey::from_sec1(peer).map_err(|_| ProviderError)?;
                let z = k.diffie_hellman(&q).map_err(|_| ProviderError)?;
                put(z.as_bytes(), out)
            }
            Self::P384(k) => {
                if peer.len() != P384_SHARE || peer[0] != UNCOMPRESSED {
                    return Err(ProviderError);
                }
                let q = ecc_p384::PublicKey::from_sec1(peer).map_err(|_| ProviderError)?;
                let z = k.diffie_hellman(&q).map_err(|_| ProviderError)?;
                put(z.as_bytes(), out)
            }
        }
    }
}

pub enum KemKey {
    MlKem768(Box<mlkem768::DecapsulationKey>),
    MlKem1024(Box<mlkem1024::DecapsulationKey>),
}

impl KemKey {
    #[must_use]
    pub fn from_seed(params: MlKem, seed: &[u8; 64]) -> Self {
        match params {
            MlKem::MlKem768 => {
                Self::MlKem768(Box::new(mlkem768::DecapsulationKey::from_seed(seed)))
            }
            MlKem::MlKem1024 => {
                Self::MlKem1024(Box::new(mlkem1024::DecapsulationKey::from_seed(seed)))
            }
        }
    }

    pub fn from_bytes(params: MlKem, dk: &[u8]) -> Result<Self, ProviderError> {
        Ok(match params {
            MlKem::MlKem768 => Self::MlKem768(Box::new(
                mlkem768::DecapsulationKey::from_bytes(dk.try_into().map_err(|_| ProviderError)?)
                    .map_err(|_| ProviderError)?,
            )),
            MlKem::MlKem1024 => Self::MlKem1024(Box::new(
                mlkem1024::DecapsulationKey::from_bytes(dk.try_into().map_err(|_| ProviderError)?)
                    .map_err(|_| ProviderError)?,
            )),
        })
    }

    #[must_use]
    pub fn encapsulation_key(&self) -> &[u8] {
        match self {
            Self::MlKem768(k) => k.encapsulation_key().as_bytes(),
            Self::MlKem1024(k) => k.encapsulation_key().as_bytes(),
        }
    }

    pub(crate) fn generate<E: Entropy>(
        params: MlKem,
        entropy: &E,
        ek: &mut [u8],
    ) -> Result<Self, ProviderError> {
        let mut seed = [0u8; 64];
        let drawn = draw(entropy, &mut seed);
        let key = drawn.map(|()| Self::from_seed(params, &seed));
        seed.wipe();
        let key = key?;
        let e = key.encapsulation_key();
        if e.len() != ek.len() {
            return Err(ProviderError);
        }
        ek.copy_from_slice(e);
        Ok(key)
    }
}

impl KemSecret for KemKey {
    fn decapsulate(self, ciphertext: &[u8], out: &mut [u8; 32]) -> Result<(), ProviderError> {
        let ss = match &self {
            Self::MlKem768(k) => k.decapsulate(ciphertext.try_into().map_err(|_| ProviderError)?),
            Self::MlKem1024(k) => k.decapsulate(ciphertext.try_into().map_err(|_| ProviderError)?),
        };
        out.copy_from_slice(ss.as_bytes());
        Ok(())
    }
}
