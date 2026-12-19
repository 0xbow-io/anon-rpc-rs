#[cfg(feature = "oracle")]
use hmac::{KeyInit as _, Mac as _};
#[cfg(feature = "oracle")]
use sha2::Digest as _;
use sha2_hmac as ours;

use crate::OUT_MAX;

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum FromPrk {
    PrkRefused,
    LengthRefused,
    Okm(Vec<u8>),
}

pub(crate) trait Oracle {
    type Ours: ours::HashFunction;
    const NAME: &'static str;
    const CHECK: usize;
    const RING_KDF: bool;
    fn oneshot(message: &[u8]) -> Vec<u8>;
    fn resume(message: &[u8]) -> Vec<u8>;
    fn digest(message: &[u8]) -> Vec<u8>;
    fn hmac(key: &[u8], message: &[u8]) -> Vec<u8>;
    fn hmac_verify_truncated(key: &[u8], message: &[u8], tag: &[u8]) -> bool;
    fn hkdf_extract(salt: Option<&[u8]>, ikm: &[u8]) -> Vec<u8>;
    fn hkdf_expand(salt: Option<&[u8]>, ikm: &[u8], info: &[u8], len: usize) -> Option<Vec<u8>>;
    fn hkdf_from_prk(prk: &[u8], info: &[u8], len: usize) -> FromPrk;
    fn mgf1(seed: &[u8], len: usize) -> Vec<u8>;
    fn pbkdf2(password: &[u8], salt: &[u8], iterations: u32, len: usize) -> Vec<u8>;
    #[cfg(feature = "oracle")]
    fn ring_digest() -> Option<&'static ring::digest::Algorithm>;
    #[cfg(feature = "oracle")]
    fn ring_hmac() -> Option<ring::hmac::Algorithm>;
    #[cfg(feature = "oracle")]
    fn ring_hkdf() -> Option<ring::hkdf::Algorithm>;
    #[cfg(feature = "oracle")]
    fn ring_pbkdf2() -> Option<ring::pbkdf2::Algorithm>;
}

pub(crate) const MGF1_MAX_COUNTERS: usize = OUT_MAX / 28 + 1;

#[cfg(feature = "oracle")]
fn mgf1_spec<D: sha2::Digest>(seed: &[u8], len: usize) -> Vec<u8> {
    let mut mask = Vec::with_capacity(len + 64);
    let mut counter: u32 = 0;
    while mask.len() < len {
        assert!(
            usize::try_from(counter).is_ok_and(|c| c < MGF1_MAX_COUNTERS),
            "an output below OUT_MAX"
        );
        mask.extend_from_slice(
            &D::new()
                .chain_update(seed)
                .chain_update(counter.to_be_bytes())
                .finalize(),
        );
        counter += 1;
    }
    mask.truncate(len);
    mask
}

#[cfg(feature = "oracle")]
pub(crate) struct Len(pub(crate) usize);

#[cfg(feature = "oracle")]
impl ring::hkdf::KeyType for Len {
    fn len(&self) -> usize {
        self.0
    }
}

#[cfg(feature = "oracle")]
pub(crate) fn ring_expand(prk: &ring::hkdf::Prk, info: &[u8], len: usize) -> Option<Vec<u8>> {
    let info = [info];
    let okm = prk.expand(&info, Len(len)).ok()?;
    let mut out = vec![0u8; len];
    okm.fill(&mut out).expect("the length ring accepted");
    Some(out)
}

macro_rules! oracle {
    ($oracle:ident, $name:literal, $check:expr, $ours:ident, $oneshot:ident, $rc:ident,
     $iv:ident, $compress:ident, $block:ident,
     $ring_digest:expr, $ring_hmac:expr, $ring_hkdf:expr, $ring_pbkdf2:expr, $ring_kdf:literal) => {
        pub(crate) struct $oracle;

        impl Oracle for $oracle {
            type Ours = ours::$ours;
            const NAME: &'static str = $name;
            const CHECK: usize = $check;
            const RING_KDF: bool = $ring_kdf;

            fn oneshot(message: &[u8]) -> Vec<u8> {
                ours::$oneshot(message).to_vec()
            }

            fn resume(message: &[u8]) -> Vec<u8> {
                let (blocks, rest) = message.as_chunks::<{ ours::$block }>();
                let mut state = ours::$iv;
                ours::$compress(&mut state, blocks);
                let mut hasher = ours::$ours::from_state(
                    state,
                    u64::try_from(blocks.len()).expect("a slice length fits u64"),
                );
                hasher.update(rest);
                hasher.finalize().to_vec()
            }

            fn digest(message: &[u8]) -> Vec<u8> {
                oracle_or!(
                    sha2::$rc::digest(message).to_vec(),
                    ours::$oneshot(message).to_vec()
                )
            }

            fn hmac(key: &[u8], message: &[u8]) -> Vec<u8> {
                oracle_or!(
                    {
                        let mut mac =
                            hmac::Hmac::<sha2::$rc>::new_from_slice(key).expect("any key");
                        mac.update(message);
                        mac.finalize().into_bytes().to_vec()
                    },
                    ours::hmac::<ours::$ours>(key, message).as_ref().to_vec()
                )
            }

            fn hmac_verify_truncated(key: &[u8], message: &[u8], tag: &[u8]) -> bool {
                oracle_or!(
                    {
                        let mut mac =
                            hmac::Hmac::<sha2::$rc>::new_from_slice(key).expect("any key");
                        mac.update(message);
                        mac.verify_truncated_left(tag).is_ok()
                    },
                    {
                        let mut mac = ours::Hmac::<ours::$ours>::new(key);
                        mac.update(message);
                        mac.verify_truncated(tag).is_ok()
                    }
                )
            }

            fn hkdf_extract(salt: Option<&[u8]>, ikm: &[u8]) -> Vec<u8> {
                oracle_or!(
                    hkdf::Hkdf::<sha2::$rc>::extract(salt, ikm).0.to_vec(),
                    provisional_hkdf::Hkdf::<ours::$ours>::extract(salt, ikm)
                        .0
                        .as_ref()
                        .to_vec()
                )
            }

            fn hkdf_expand(
                salt: Option<&[u8]>,
                ikm: &[u8],
                info: &[u8],
                len: usize,
            ) -> Option<Vec<u8>> {
                let mut okm = vec![0u8; len];
                oracle_or!(
                    hkdf::Hkdf::<sha2::$rc>::new(salt, ikm).expand(info, &mut okm),
                    provisional_hkdf::Hkdf::<ours::$ours>::extract(salt, ikm)
                        .1
                        .expand(info, &mut okm)
                )
                .ok()
                .map(|()| okm)
            }

            fn hkdf_from_prk(prk: &[u8], info: &[u8], len: usize) -> FromPrk {
                let Ok(hkdf) = oracle_or!(
                    hkdf::Hkdf::<sha2::$rc>::from_prk(prk),
                    provisional_hkdf::Hkdf::<ours::$ours>::from_prk(prk)
                ) else {
                    return FromPrk::PrkRefused;
                };
                let mut okm = vec![0u8; len];
                match hkdf.expand(info, &mut okm) {
                    Ok(()) => FromPrk::Okm(okm),
                    Err(_) => FromPrk::LengthRefused,
                }
            }

            fn mgf1(seed: &[u8], len: usize) -> Vec<u8> {
                oracle_or!(mgf1_spec::<sha2::$rc>(seed, len), {
                    let mut mask = vec![0u8; len];
                    ours::mgf1::<ours::$ours>(seed, &mut mask).expect("an output below OUT_MAX");
                    mask
                })
            }

            fn pbkdf2(password: &[u8], salt: &[u8], iterations: u32, len: usize) -> Vec<u8> {
                let mut out = vec![0u8; len];
                oracle_or!(
                    pbkdf2::pbkdf2_hmac::<sha2::$rc>(password, salt, iterations, &mut out),
                    provisional_pbkdf2::pbkdf2::<ours::$ours>(password, salt, iterations, &mut out)
                        .unwrap_or_default()
                );
                out
            }

            #[cfg(feature = "oracle")]
            fn ring_digest() -> Option<&'static ring::digest::Algorithm> {
                $ring_digest
            }

            #[cfg(feature = "oracle")]
            fn ring_hmac() -> Option<ring::hmac::Algorithm> {
                $ring_hmac
            }

            #[cfg(feature = "oracle")]
            fn ring_hkdf() -> Option<ring::hkdf::Algorithm> {
                $ring_hkdf
            }

            #[cfg(feature = "oracle")]
            fn ring_pbkdf2() -> Option<ring::pbkdf2::Algorithm> {
                $ring_pbkdf2
            }
        }
    };
}

oracle!(
    S224,
    "SHA-224",
    2,
    Sha224,
    sha224,
    Sha224,
    SHA224_IV,
    sha256_compress,
    SHA256_BLOCK_LEN,
    None,
    None,
    None,
    None,
    false
);
oracle!(
    S256,
    "SHA-256",
    3,
    Sha256,
    sha256,
    Sha256,
    SHA256_IV,
    sha256_compress,
    SHA256_BLOCK_LEN,
    Some(&ring::digest::SHA256),
    Some(ring::hmac::HMAC_SHA256),
    Some(ring::hkdf::HKDF_SHA256),
    Some(ring::pbkdf2::PBKDF2_HMAC_SHA256),
    true
);
oracle!(
    S384,
    "SHA-384",
    4,
    Sha384,
    sha384,
    Sha384,
    SHA384_IV,
    sha512_compress,
    SHA512_BLOCK_LEN,
    Some(&ring::digest::SHA384),
    Some(ring::hmac::HMAC_SHA384),
    Some(ring::hkdf::HKDF_SHA384),
    Some(ring::pbkdf2::PBKDF2_HMAC_SHA384),
    true
);
oracle!(
    S512,
    "SHA-512",
    5,
    Sha512,
    sha512,
    Sha512,
    SHA512_IV,
    sha512_compress,
    SHA512_BLOCK_LEN,
    Some(&ring::digest::SHA512),
    Some(ring::hmac::HMAC_SHA512),
    Some(ring::hkdf::HKDF_SHA512),
    Some(ring::pbkdf2::PBKDF2_HMAC_SHA512),
    true
);
oracle!(
    S512_224,
    "SHA-512/224",
    6,
    Sha512_224,
    sha512_224,
    Sha512_224,
    SHA512_224_IV,
    sha512_compress,
    SHA512_BLOCK_LEN,
    None,
    None,
    None,
    None,
    false
);
oracle!(
    S512_256,
    "SHA-512/256",
    7,
    Sha512_256,
    sha512_256,
    Sha512_256,
    SHA512_256_IV,
    sha512_compress,
    SHA512_BLOCK_LEN,
    Some(&ring::digest::SHA512_256),
    None,
    None,
    None,
    false
);
