#[cfg(feature = "oracle")]
use aws_lc_rs::signature::{self, RsaParameters, RsaPublicKeyComponents};
#[cfg(feature = "oracle")]
use rsa::{BoxedUint, Pkcs1v15Sign, Pss};
use rsa_verify::{DIGEST_PARTS, HashId, Hashes, KeyError, PssParams, PublicKey, Refusal, Sha2};
#[cfg(feature = "oracle")]
use sha2::digest::{Digest, FixedOutputReset};

use crate::encode::digest;
use crate::input::Scheme;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ours {
    Valid,
    Key(KeyError),
    Refused(Refusal),
}

impl Ours {
    pub fn accepted(self) -> bool {
        self == Self::Valid
    }
}

struct FuzzHashes;

impl Hashes for FuzzHashes {
    fn supports(&self, _id: HashId) -> bool {
        true
    }

    fn digest(&self, id: HashId, parts: [&[u8]; DIGEST_PARTS], out: &mut [u8]) {
        if id == HashId::Sha1 {
            out.copy_from_slice(&digest(id, &parts));
        } else {
            Sha2.digest(id, parts, out);
        }
    }
}

pub fn ours(n: &[u8], e: &[u8], scheme: Scheme, message: &[u8], signature: &[u8]) -> Ours {
    let key = match PublicKey::new(n, e) {
        Ok(key) => key,
        Err(error) => return Ours::Key(error),
    };
    let result = match scheme {
        Scheme::Pss { hash, salt_len } => {
            let params = PssParams {
                hash,
                mgf_hash: hash,
                salt_len,
            };
            rsa_verify::verify_pss(&FuzzHashes, &params, &key, message, signature)
        }
        Scheme::Pkcs1 { hash } => {
            rsa_verify::verify_pkcs1v15(&FuzzHashes, hash, &key, message, signature)
        }
    };
    result.map_or_else(Ours::Refused, |()| Ours::Valid)
}

#[cfg(feature = "oracle")]
pub fn rustcrypto(n: &[u8], e: &[u8], scheme: Scheme, message: &[u8], signature: &[u8]) -> bool {
    let key = rsa::PublicKey::new(
        BoxedUint::from_be_slice_vartime(n),
        BoxedUint::from_be_slice_vartime(e),
    );
    let Ok(key) = key else {
        return false;
    };
    let hashed = digest(scheme.hash(), &[message]);
    match scheme {
        Scheme::Pss { hash, salt_len } => pss_verify(&key, hash, salt_len, &hashed, signature),
        Scheme::Pkcs1 { hash } => key.verify(pkcs1_padding(hash), &hashed, signature),
    }
    .is_ok()
}

#[cfg(feature = "oracle")]
fn pss_verify(
    key: &rsa::PublicKey,
    hash: HashId,
    salt_len: usize,
    hashed: &[u8],
    signature: &[u8],
) -> rsa::Result<()> {
    fn run<D: Digest + FixedOutputReset>(
        key: &rsa::PublicKey,
        salt_len: usize,
        hashed: &[u8],
        signature: &[u8],
    ) -> rsa::Result<()> {
        key.verify(Pss::<D>::new_with_salt(salt_len), hashed, signature)
    }
    match hash {
        HashId::Sha1 => run::<sha1::Sha1>(key, salt_len, hashed, signature),
        HashId::Sha224 => run::<sha2::Sha224>(key, salt_len, hashed, signature),
        HashId::Sha256 => run::<sha2::Sha256>(key, salt_len, hashed, signature),
        HashId::Sha384 => run::<sha2::Sha384>(key, salt_len, hashed, signature),
        HashId::Sha512 => run::<sha2::Sha512>(key, salt_len, hashed, signature),
        HashId::Sha512_224 | HashId::Sha512_256 => unreachable!("the harness doesn't sign with it"),
    }
}

#[cfg(feature = "oracle")]
pub fn pkcs1_padding(hash: HashId) -> Pkcs1v15Sign {
    match hash {
        HashId::Sha1 => Pkcs1v15Sign::new::<sha1::Sha1>(),
        HashId::Sha224 => Pkcs1v15Sign::new::<sha2::Sha224>(),
        HashId::Sha256 => Pkcs1v15Sign::new::<sha2::Sha256>(),
        HashId::Sha384 => Pkcs1v15Sign::new::<sha2::Sha384>(),
        HashId::Sha512 => Pkcs1v15Sign::new::<sha2::Sha512>(),
        HashId::Sha512_224 | HashId::Sha512_256 => unreachable!("the harness doesn't sign with it"),
    }
}

pub fn aws_lc_min_bits(scheme: Scheme) -> Option<usize> {
    Some(match scheme {
        Scheme::Pss { hash, salt_len } if salt_len == hash.output_len() => match hash {
            HashId::Sha256 | HashId::Sha384 | HashId::Sha512 => 2048,
            _ => return None,
        },
        Scheme::Pss { .. } => return None,
        Scheme::Pkcs1 { hash } => match hash {
            HashId::Sha1 | HashId::Sha256 | HashId::Sha512 => 1024,
            HashId::Sha384 => 2048,
            _ => return None,
        },
    })
}

#[cfg(feature = "oracle")]
pub fn aws_lc_params(scheme: Scheme) -> Option<(&'static RsaParameters, usize)> {
    Some(match scheme {
        Scheme::Pss { hash, salt_len } if salt_len == hash.output_len() => match hash {
            HashId::Sha256 => (&signature::RSA_PSS_2048_8192_SHA256, 2048),
            HashId::Sha384 => (&signature::RSA_PSS_2048_8192_SHA384, 2048),
            HashId::Sha512 => (&signature::RSA_PSS_2048_8192_SHA512, 2048),
            _ => return None,
        },
        Scheme::Pss { .. } => return None,
        Scheme::Pkcs1 { hash } => match hash {
            HashId::Sha1 => (
                &signature::RSA_PKCS1_1024_8192_SHA1_FOR_LEGACY_USE_ONLY,
                1024,
            ),
            HashId::Sha256 => (
                &signature::RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
                1024,
            ),
            HashId::Sha384 => (&signature::RSA_PKCS1_2048_8192_SHA384, 2048),
            HashId::Sha512 => (
                &signature::RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY,
                1024,
            ),
            _ => return None,
        },
    })
}

#[cfg(feature = "oracle")]
pub fn aws_lc(
    params: &RsaParameters,
    n: &[u8],
    e: &[u8],
    message: &[u8],
    signature: &[u8],
) -> bool {
    RsaPublicKeyComponents { n, e }
        .verify(params, message, signature)
        .is_ok()
}
