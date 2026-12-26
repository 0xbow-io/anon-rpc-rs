use alloc::sync::Arc;
use alloc::vec::Vec;

use tls_client::roots::Roots;
use x509_verify::der::{SEQUENCE, read_tlv};

use crate::prepared::PREPARED;

pub const MOZILLA_ROOTS: &[u8] =
    include_bytes!("../../../libs/tls-stream/crates/tls-stream/src/roots.der");
pub const ROOTS_MAX: usize = 512;

pub(crate) const fn span(start: usize, end: usize) -> &'static [u8] {
    MOZILLA_ROOTS.split_at(end).0.split_at(start).1
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootsError {
    NotACertificate,
    TooMany,
}

pub fn certificates(bundle: &[u8]) -> Result<Vec<&[u8]>, RootsError> {
    let mut certs = Vec::new();
    let mut at = 0;
    // Bound: each pass takes one whole certificate, and at most ROOTS_MAX pass.
    while at < bundle.len() {
        if certs.len() >= ROOTS_MAX {
            return Err(RootsError::TooMany);
        }
        let tlv = read_tlv(bundle, at).map_err(|_| RootsError::NotACertificate)?;
        let cert = bundle
            .get(at..tlv.end)
            .filter(|_| tlv.tag == SEQUENCE && tlv.end > at)
            .ok_or(RootsError::NotACertificate)?;
        certs.push(cert);
        at = tlv.end;
    }
    Ok(certs)
}

pub fn mozilla() -> Arc<Roots> {
    Arc::new(Roots::prepared(&PREPARED))
}

pub fn parse(bundle: &[u8]) -> Result<Roots, RootsError> {
    let mut roots = Roots::new();
    for cert in certificates(bundle)? {
        roots
            .add(cert.to_vec())
            .map_err(|_| RootsError::NotACertificate)?;
    }
    Ok(roots)
}
