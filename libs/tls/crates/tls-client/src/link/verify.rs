use core::cell::Cell;

use x509_verify::DateTime;
use x509_verify::cert::Certificate;
use x509_verify::extensions::Decoded;
use x509_verify::signature::PublicKey;

use crate::client::ServerName;
use crate::error::{AlertDescription, Error};
use crate::messages::Chain;
use crate::provider::{Provider, TranscriptHash};
use crate::suite::{HashAlg, MAX_HASH_LEN};
use crate::verify::{Authenticator, chain_alert};

pub const LEAF_DIGEST_LEN: usize = 32;

#[derive(Debug, Default)]
pub struct LinkVerifier {
    leaf_sha256: Cell<Option<[u8; LEAF_DIGEST_LEN]>>,
}

impl LinkVerifier {
    pub const fn new() -> Self {
        Self {
            leaf_sha256: Cell::new(None),
        }
    }

    pub fn leaf_sha256(&self) -> Option<[u8; LEAF_DIGEST_LEN]> {
        self.leaf_sha256.get()
    }
}

impl<P: Provider> Authenticator<P> for LinkVerifier {
    fn authenticate<'k>(
        &self,
        p: &P,
        chain: &Chain<'k>,
        _server: ServerName<'_>,
        _now: DateTime,
    ) -> Result<PublicKey<'k>, Error> {
        assert!(!chain.is_empty(), "the handshake refuses an empty chain");
        let leaf = chain.cert(0);
        let cert = Certificate::decode(leaf)
            .map_err(|e| Error::Certificate(AlertDescription::BadCertificate, e))?;
        let extensions =
            Decoded::decode(&cert.tbs).map_err(|e| Error::Certificate(chain_alert(e), e))?;
        if extensions.unknown_critical {
            let e = x509_verify::Error::UnknownCriticalExtension;
            return Err(Error::Certificate(chain_alert(e), e));
        }
        let key =
            PublicKey::decode(&cert.tbs.spki).map_err(|e| Error::Certificate(chain_alert(e), e))?;
        let mut h = p.hash(HashAlg::Sha256);
        h.update(leaf);
        let mut digest = [0u8; MAX_HASH_LEN];
        let n = h.current(&mut digest);
        assert!(n == LEAF_DIGEST_LEN, "SHA-256 is 32 octets");
        let mut leaf_sha256 = [0u8; LEAF_DIGEST_LEN];
        leaf_sha256.iter_mut().zip(digest).for_each(|(d, s)| *d = s);
        self.leaf_sha256.set(Some(leaf_sha256));
        Ok(key)
    }
}
