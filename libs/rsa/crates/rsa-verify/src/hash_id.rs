#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashId {
    Sha1,
    Sha224,
    Sha256,
    Sha384,
    Sha512,
    Sha512_224,
    Sha512_256,
}

pub const MAX_DIGEST_LEN: usize = 64;

pub const MAX_PREFIX_LEN: usize = 19;

const SHA1_PREFIX: [u8; 15] = [
    0x30, 0x21, 0x30, 0x09, 0x06, 0x05, 0x2b, 0x0e, 0x03, 0x02, 0x1a, 0x05, 0x00, 0x04, 0x14,
];
const SHA224_PREFIX: [u8; 19] = [
    0x30, 0x2d, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x04, 0x05,
    0x00, 0x04, 0x1c,
];
const SHA256_PREFIX: [u8; 19] = [
    0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05,
    0x00, 0x04, 0x20,
];
const SHA384_PREFIX: [u8; 19] = [
    0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02, 0x05,
    0x00, 0x04, 0x30,
];
const SHA512_PREFIX: [u8; 19] = [
    0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03, 0x05,
    0x00, 0x04, 0x40,
];
const SHA512_224_PREFIX: [u8; 19] = [
    0x30, 0x2d, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x05, 0x05,
    0x00, 0x04, 0x1c,
];
const SHA512_256_PREFIX: [u8; 19] = [
    0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x06, 0x05,
    0x00, 0x04, 0x20,
];

impl HashId {
    #[must_use]
    pub const fn output_len(self) -> usize {
        match self {
            Self::Sha1 => 20,
            Self::Sha224 | Self::Sha512_224 => 28,
            Self::Sha256 | Self::Sha512_256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }

    pub(crate) const fn output_len_octet(self) -> &'static [u8] {
        match self {
            Self::Sha1 => &[20],
            Self::Sha224 | Self::Sha512_224 => &[28],
            Self::Sha256 | Self::Sha512_256 => &[32],
            Self::Sha384 => &[48],
            Self::Sha512 => &[64],
        }
    }

    #[must_use]
    pub const fn digest_info_prefix(self) -> &'static [u8] {
        match self {
            Self::Sha1 => &SHA1_PREFIX,
            Self::Sha224 => &SHA224_PREFIX,
            Self::Sha256 => &SHA256_PREFIX,
            Self::Sha384 => &SHA384_PREFIX,
            Self::Sha512 => &SHA512_PREFIX,
            Self::Sha512_224 => &SHA512_224_PREFIX,
            Self::Sha512_256 => &SHA512_256_PREFIX,
        }
    }

    #[must_use]
    pub const fn max_octets(self) -> u128 {
        match self {
            Self::Sha1 | Self::Sha224 | Self::Sha256 => (1 << 61) - 1,
            Self::Sha384 | Self::Sha512 | Self::Sha512_224 | Self::Sha512_256 => (1 << 125) - 1,
        }
    }

    #[must_use]
    pub const fn too_long(self, len: usize) -> bool {
        len as u128 > self.max_octets()
    }
}

pub const DIGEST_PARTS: usize = 3;

pub trait Hashes {
    fn supports(&self, id: HashId) -> bool;

    fn digest(&self, id: HashId, parts: [&[u8]; DIGEST_PARTS], out: &mut [u8]);
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sha2;

macro_rules! digest_with {
    ($hash:ident, $parts:ident, $out:ident) => {{
        let mut hasher = sha2_hmac::$hash::new();
        hasher.update($parts[0]);
        hasher.update($parts[1]);
        hasher.update($parts[2]);
        $out.copy_from_slice(&hasher.finalize());
    }};
}

impl Hashes for Sha2 {
    fn supports(&self, id: HashId) -> bool {
        !matches!(id, HashId::Sha1)
    }

    fn digest(&self, id: HashId, parts: [&[u8]; DIGEST_PARTS], out: &mut [u8]) {
        assert!(self.supports(id), "callers check `supports` first");
        assert!(out.len() == id.output_len(), "the digest fills `out`");
        match id {
            HashId::Sha1 => {}
            HashId::Sha224 => digest_with!(Sha224, parts, out),
            HashId::Sha256 => digest_with!(Sha256, parts, out),
            HashId::Sha384 => digest_with!(Sha384, parts, out),
            HashId::Sha512 => digest_with!(Sha512, parts, out),
            HashId::Sha512_224 => digest_with!(Sha512_224, parts, out),
            HashId::Sha512_256 => digest_with!(Sha512_256, parts, out),
        }
    }
}
