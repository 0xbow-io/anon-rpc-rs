use std::sync::Arc;

use tls_client::roots::Roots;
use tls_client::{CipherSuite, NamedGroup};
use x509_verify::der::{SEQUENCE, read_tlv};

use crate::bounds::ROOTS_MAX;
use crate::error::TlsError;
use crate::prepared::{PREPARED, PREPARED_COUNT};

pub(crate) const MOZILLA_ROOTS: &[u8] = include_bytes!("roots.der");

pub(crate) const fn span(start: usize, end: usize) -> &'static [u8] {
    MOZILLA_ROOTS.split_at(end).0.split_at(start).1
}

pub(crate) const SUITES: [CipherSuite; 3] = [
    CipherSuite::Aes128GcmSha256,
    CipherSuite::Aes256GcmSha384,
    CipherSuite::ChaCha20Poly1305Sha256,
];
pub(crate) const GROUPS: [NamedGroup; 5] = [
    NamedGroup::X25519MlKem768,
    NamedGroup::SecP384r1MlKem1024,
    NamedGroup::X25519,
    NamedGroup::Secp256r1,
    NamedGroup::Secp384r1,
];
pub(crate) const KEY_SHARES: [NamedGroup; 2] = [NamedGroup::X25519MlKem768, NamedGroup::X25519];
pub(crate) const ALPN_HTTP1: [&[u8]; 1] = [b"http/1.1"];
pub(crate) const ALPN_HTTP2: [&[u8]; 2] = [b"h2", b"http/1.1"];
pub(crate) const ALPN_H2: &[u8] = b"h2";

const _: () = assert!(KEY_SHARES.len() <= tls_client::group::MAX_KEY_SHARES);
const _: () = assert!(GROUPS.len() == NamedGroup::DEFAULT.len() + 1);
#[expect(
    clippy::cast_possible_truncation,
    reason = "the assertion below bounds it by ROOTS_MAX"
)]
const PREPARED_COUNT_U32: u32 = PREPARED_COUNT as u32;
const _: () = assert!(PREPARED_COUNT_U32 > 0 && PREPARED_COUNT_U32 <= ROOTS_MAX);
const _: () = assert!(PREPARED_COUNT_U32 as usize == PREPARED_COUNT);

#[derive(Clone)]
pub struct TlsConfig {
    pub(crate) roots: Arc<Roots>,
    pub(crate) root_count: u32,
    #[cfg(feature = "sim")]
    pub(crate) armed: Option<&'static str>,
}

impl TlsConfig {
    pub fn mozilla() -> Result<Arc<Self>, TlsError> {
        Ok(Self::holding(
            Roots::prepared(&PREPARED),
            PREPARED_COUNT_U32,
        ))
    }

    pub fn from_der_roots(bundle: &[u8]) -> Result<Arc<Self>, TlsError> {
        let mut roots = Roots::new();
        let root_count = add_roots(&mut roots, bundle, 0)?;
        if root_count == 0 {
            return Err(TlsError::Roots);
        }
        Ok(Self::holding(roots, root_count))
    }

    pub fn mozilla_and(bundle: &[u8]) -> Result<Arc<Self>, TlsError> {
        let mut roots = Roots::prepared(&PREPARED);
        let root_count = add_roots(&mut roots, bundle, PREPARED_COUNT_U32)?;
        Ok(Self::holding(roots, root_count))
    }

    fn holding(roots: Roots, root_count: u32) -> Arc<Self> {
        Arc::new(Self {
            roots: Arc::new(roots),
            root_count,
            #[cfg(feature = "sim")]
            armed: None,
        })
    }

    pub fn roots(&self) -> &Roots {
        &self.roots
    }

    pub fn root_count(&self) -> u32 {
        self.root_count
    }
}

fn add_roots(roots: &mut Roots, bundle: &[u8], held: u32) -> Result<u32, TlsError> {
    let mut at = 0;
    let mut root_count = held;
    // Bound: each pass takes one whole certificate, at most ROOTS_MAX in all.
    while at < bundle.len() {
        if root_count == ROOTS_MAX {
            return Err(TlsError::Roots);
        }
        let tlv = read_tlv(bundle, at).map_err(|_| TlsError::Roots)?;
        if tlv.tag != SEQUENCE {
            return Err(TlsError::Roots);
        }
        assert!(
            tlv.end > at && tlv.end <= bundle.len(),
            "a TLV lies in its input"
        );
        let der = bundle.get(at..tlv.end).ok_or(TlsError::Roots)?;
        roots.add(der.to_vec()).map_err(|_| TlsError::Roots)?;
        root_count += 1;
        at = tlv.end;
    }
    Ok(root_count)
}
