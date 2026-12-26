pub(crate) const DIGEST_MAX_BYTES: usize = 64;

pub(crate) const PRE_HASH_OID_BYTES: usize = 11;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PreHash {
    Sha224,
    Sha256,
    Sha384,
    Sha512,
    Sha512_224,
    Sha512_256,
    Sha3_224,
    Sha3_256,
    Sha3_384,
    Sha3_512,
    Shake128,
    Shake256,
}

impl PreHash {
    pub const fn oid(self) -> [u8; PRE_HASH_OID_BYTES] {
        let arc = match self {
            Self::Sha256 => 0x01,
            Self::Sha384 => 0x02,
            Self::Sha512 => 0x03,
            Self::Sha224 => 0x04,
            Self::Sha512_224 => 0x05,
            Self::Sha512_256 => 0x06,
            Self::Sha3_224 => 0x07,
            Self::Sha3_256 => 0x08,
            Self::Sha3_384 => 0x09,
            Self::Sha3_512 => 0x0a,
            Self::Shake128 => 0x0b,
            Self::Shake256 => 0x0c,
        };
        [
            0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, arc,
        ]
    }

    pub const fn digest_len(self) -> usize {
        match self {
            Self::Sha224 | Self::Sha512_224 | Self::Sha3_224 => 28,
            Self::Sha256 | Self::Sha512_256 | Self::Sha3_256 | Self::Shake128 => 32,
            Self::Sha384 | Self::Sha3_384 => 48,
            Self::Sha512 | Self::Sha3_512 | Self::Shake256 => 64,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `prehash_digest_spec` proves every index in range"
    )]
    pub fn digest(self, message: &[u8]) -> [u8; DIGEST_MAX_BYTES] {
        let mut out = [0u8; DIGEST_MAX_BYTES];
        let len = self.digest_len();
        match self {
            Self::Sha224 => out[..len].copy_from_slice(&sha2_hmac::sha224(message)),
            Self::Sha256 => out[..len].copy_from_slice(&sha2_hmac::sha256(message)),
            Self::Sha384 => out[..len].copy_from_slice(&sha2_hmac::sha384(message)),
            Self::Sha512 => out[..len].copy_from_slice(&sha2_hmac::sha512(message)),
            Self::Sha512_224 => out[..len].copy_from_slice(&sha2_hmac::sha512_224(message)),
            Self::Sha512_256 => out[..len].copy_from_slice(&sha2_hmac::sha512_256(message)),
            Self::Sha3_224 => out[..len].copy_from_slice(&keccak_kmac::sha3_224(message)),
            Self::Sha3_256 => out[..len].copy_from_slice(&keccak_kmac::sha3_256(message)),
            Self::Sha3_384 => out[..len].copy_from_slice(&keccak_kmac::sha3_384(message)),
            Self::Sha3_512 => out[..len].copy_from_slice(&keccak_kmac::sha3_512(message)),
            Self::Shake128 => keccak_kmac::shake128(message, &mut out[..len]),
            Self::Shake256 => keccak_kmac::shake256(message, &mut out[..len]),
        }
        out
    }
}
