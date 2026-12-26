use x509_verify::cert::Certificate;
use x509_verify::extensions::Decoded;
use x509_verify::signature::PublicKey;

use crate::error::{AlertDescription, Error};
use crate::messages::Chain;
use crate::provider::{Provider, TranscriptHash};
use crate::suite::{HashAlg, MAX_HASH_LEN};
use crate::verify::chain_alert;

pub const LEAF_DIGEST_LEN: usize = 32;

#[expect(
    clippy::inline_always,
    reason = "measured: inlined, `authenticate` compiles to the instructions it had before the split"
)]
#[inline(always)]
pub(super) fn leaf_key<'k, P: Provider>(
    p: &P,
    chain: &Chain<'k>,
    digest: &mut [u8; MAX_HASH_LEN],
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
    let n = h.current(digest);
    assert!(n == LEAF_DIGEST_LEN, "SHA-256 is 32 octets");
    Ok(key)
}
