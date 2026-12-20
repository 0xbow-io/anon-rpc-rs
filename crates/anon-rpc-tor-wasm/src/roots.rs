use alloc::sync::Arc;
use alloc::vec::Vec;

use tls_client::roots::Roots;

pub const ROOTS_FILE: &[u8] = include_bytes!("../roots/webpki-root-certs.bin");
pub const ROOTS_MAX: usize = 512;
pub const LEN_PREFIX_LEN: usize = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootsError {
    Truncated,
    TooMany,
}

pub fn certificates(file: &[u8]) -> Result<Vec<&[u8]>, RootsError> {
    let mut certs = Vec::new();
    let mut rest = file;
    // Bound: each pass takes a length prefix and its certificate, and at most ROOTS_MAX pass.
    while !rest.is_empty() {
        if certs.len() >= ROOTS_MAX {
            return Err(RootsError::TooMany);
        }
        let (prefix, tail) = rest
            .split_first_chunk::<LEN_PREFIX_LEN>()
            .ok_or(RootsError::Truncated)?;
        let len = usize::from(u16::from_be_bytes(*prefix));
        let (cert, tail) = tail.split_at_checked(len).ok_or(RootsError::Truncated)?;
        certs.push(cert);
        rest = tail;
    }
    Ok(certs)
}

pub fn encode(certs: &[&[u8]]) -> Vec<u8> {
    assert!(
        certs.len() <= ROOTS_MAX,
        "the roots file holds at most ROOTS_MAX"
    );
    let mut file = Vec::new();
    for cert in certs {
        let len = u16::try_from(cert.len()).unwrap_or(u16::MAX);
        assert!(
            usize::from(len) == cert.len(),
            "a root certificate fits a u16 length"
        );
        file.extend_from_slice(&len.to_be_bytes());
        file.extend_from_slice(cert);
    }
    file
}

pub struct Loaded {
    pub roots: Arc<Roots>,
    pub added: u16,
    pub refused: u16,
}

pub fn load(file: &[u8]) -> Result<Loaded, RootsError> {
    let certs = certificates(file)?;
    let mut roots = Roots::new();
    let (mut added, mut refused) = (0u16, 0u16);
    for cert in certs {
        match roots.add(cert.to_vec()) {
            Ok(()) => added += 1,
            Err(_) => refused += 1,
        }
    }
    Ok(Loaded {
        roots: Arc::new(roots),
        added,
        refused,
    })
}
