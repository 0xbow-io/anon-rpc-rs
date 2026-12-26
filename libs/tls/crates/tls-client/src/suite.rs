pub const MAX_HASH_LEN: usize = 48;
pub const IV_LEN: usize = 12;
pub const TAG_LEN: usize = 16;
pub const MAX_KEY_LEN: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HashAlg {
    Sha256,
    Sha384,
}

impl HashAlg {
    #[expect(clippy::len_without_is_empty, reason = "a hash's length is never zero")]
    pub const fn len(self) -> usize {
        self.len_u8() as usize
    }

    pub const fn len_u8(self) -> u8 {
        match self {
            Self::Sha256 => 32,
            Self::Sha384 => 48,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Aead {
    Aes128Gcm,
    Aes256Gcm,
    ChaCha20Poly1305,
}

impl Aead {
    pub const fn key_len(self) -> usize {
        match self {
            Self::Aes128Gcm => 16,
            Self::Aes256Gcm | Self::ChaCha20Poly1305 => 32,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CipherSuite {
    Aes128GcmSha256,
    Aes256GcmSha384,
    ChaCha20Poly1305Sha256,
}

impl CipherSuite {
    pub const ALL: [Self; 3] = [
        Self::Aes128GcmSha256,
        Self::Aes256GcmSha384,
        Self::ChaCha20Poly1305Sha256,
    ];
    pub const DEFAULT: [Self; 2] = [Self::Aes128GcmSha256, Self::ChaCha20Poly1305Sha256];

    pub const fn code(self) -> u16 {
        match self {
            Self::Aes128GcmSha256 => 0x1301,
            Self::Aes256GcmSha384 => 0x1302,
            Self::ChaCha20Poly1305Sha256 => 0x1303,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `suite_from_code_spec` proves every index in range"
    )]
    pub fn from_code(c: u16) -> Option<Self> {
        let mut i = 0;
        // Bound: one pass per entry of the fixed `ALL` table.
        while i < Self::ALL.len() {
            if Self::ALL[i].code() == c {
                return Some(Self::ALL[i]);
            }
            i += 1;
        }
        None
    }

    pub const fn hash(self) -> HashAlg {
        match self {
            Self::Aes128GcmSha256 | Self::ChaCha20Poly1305Sha256 => HashAlg::Sha256,
            Self::Aes256GcmSha384 => HashAlg::Sha384,
        }
    }

    pub const fn aead(self) -> Aead {
        match self {
            Self::Aes128GcmSha256 => Aead::Aes128Gcm,
            Self::Aes256GcmSha384 => Aead::Aes256Gcm,
            Self::ChaCha20Poly1305Sha256 => Aead::ChaCha20Poly1305,
        }
    }
}
