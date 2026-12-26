use aes_gcm::gcm::{Aes128Gcm, Aes256Gcm};
use chacha20_poly1305::chacha20poly1305::ChaCha20Poly1305;
use tls_client::provider::{ProviderError, RecordKey};
use tls_client::suite::{Aead, IV_LEN, TAG_LEN};

pub enum Key {
    Aes128Gcm(Aes128Gcm),
    Aes256Gcm(Aes256Gcm),
    ChaCha20Poly1305(ChaCha20Poly1305),
}

impl Key {
    pub(crate) fn new(aead: Aead, key: &[u8]) -> Result<Self, ProviderError> {
        Ok(match aead {
            Aead::Aes128Gcm => Self::Aes128Gcm(Aes128Gcm::new(array(key)?)),
            Aead::Aes256Gcm => Self::Aes256Gcm(Aes256Gcm::new(array(key)?)),
            Aead::ChaCha20Poly1305 => Self::ChaCha20Poly1305(ChaCha20Poly1305::new(array(key)?)),
        })
    }
}

fn array<const N: usize>(key: &[u8]) -> Result<&[u8; N], ProviderError> {
    key.try_into().map_err(|_| ProviderError)
}

impl RecordKey for Key {
    fn seal(
        &self,
        nonce: &[u8; IV_LEN],
        aad: &[u8],
        buf: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), ProviderError> {
        let t = match self {
            Self::Aes128Gcm(k) => k.seal_in_place_detached(nonce, aad, buf),
            Self::Aes256Gcm(k) => k.seal_in_place_detached(nonce, aad, buf),
            Self::ChaCha20Poly1305(k) => k.seal_in_place_detached(nonce, aad, buf),
        }
        .map_err(|_| ProviderError)?;
        *tag = t;
        Ok(())
    }

    fn open(
        &self,
        nonce: &[u8; IV_LEN],
        aad: &[u8],
        in_out: &mut [u8],
    ) -> Result<(), ProviderError> {
        let body = in_out.len().checked_sub(TAG_LEN).ok_or(ProviderError)?;
        let (buf, tag) = in_out.split_at_mut(body);
        let tag: &[u8; TAG_LEN] = (&*tag).try_into().map_err(|_| ProviderError)?;
        match self {
            Self::Aes128Gcm(k) => k.open_in_place_detached(nonce, aad, buf, tag),
            Self::Aes256Gcm(k) => k.open_in_place_detached(nonce, aad, buf, tag),
            Self::ChaCha20Poly1305(k) => k.open_in_place_detached(nonce, aad, buf, tag),
        }
        .map_err(|_| ProviderError)
    }
}
