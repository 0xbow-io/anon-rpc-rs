use crate::error::{AlertDescription, Error, Reason};
use crate::provider::{EcdhSecret, KemSecret, Provider};

pub const MAX_CLIENT_SHARE: usize = 97 + 1568;
pub const MAX_SHARED_SECRET: usize = 48 + 32;
pub const MAX_KEY_SHARES: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ecdh {
    X25519,
    P256,
    P384,
}

impl Ecdh {
    pub const fn share_len(self) -> usize {
        match self {
            Self::X25519 => 32,
            Self::P256 => 65,
            Self::P384 => 97,
        }
    }

    pub const fn secret_len(self) -> usize {
        match self {
            Self::X25519 | Self::P256 => 32,
            Self::P384 => 48,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MlKem {
    MlKem768,
    MlKem1024,
}

impl MlKem {
    pub const fn ek_len(self) -> usize {
        match self {
            Self::MlKem768 => 1184,
            Self::MlKem1024 => 1568,
        }
    }

    pub const fn ct_len(self) -> usize {
        match self {
            Self::MlKem768 => 1088,
            Self::MlKem1024 => 1568,
        }
    }
}

pub const MLKEM_SECRET_LEN: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NamedGroup {
    Secp256r1,
    Secp384r1,
    X25519,
    X25519MlKem768,
    SecP256r1MlKem768,
    SecP384r1MlKem1024,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parts {
    pub ecdh: Ecdh,
    pub mlkem: Option<MlKem>,
    pub mlkem_first: bool,
}

impl NamedGroup {
    pub const ALL: [Self; 6] = [
        Self::Secp256r1,
        Self::Secp384r1,
        Self::X25519,
        Self::X25519MlKem768,
        Self::SecP256r1MlKem768,
        Self::SecP384r1MlKem1024,
    ];

    pub const DEFAULT: [Self; 4] = [
        Self::SecP384r1MlKem1024,
        Self::X25519MlKem768,
        Self::Secp384r1,
        Self::X25519,
    ];

    pub const DEFAULT_SHARES: [Self; 3] =
        [Self::SecP384r1MlKem1024, Self::X25519MlKem768, Self::X25519];

    pub const fn code(self) -> u16 {
        match self {
            Self::Secp256r1 => 0x0017,
            Self::Secp384r1 => 0x0018,
            Self::X25519 => 0x001d,
            Self::X25519MlKem768 => 0x11ec,
            Self::SecP256r1MlKem768 => 0x11eb,
            Self::SecP384r1MlKem1024 => 0x11ed,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `group_from_code_spec` proves every index in range"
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

    pub const fn parts(self) -> Parts {
        let (ecdh, mlkem, mlkem_first) = match self {
            Self::Secp256r1 => (Ecdh::P256, None, false),
            Self::Secp384r1 => (Ecdh::P384, None, false),
            Self::X25519 => (Ecdh::X25519, None, false),
            Self::X25519MlKem768 => (Ecdh::X25519, Some(MlKem::MlKem768), true),
            Self::SecP256r1MlKem768 => (Ecdh::P256, Some(MlKem::MlKem768), false),
            Self::SecP384r1MlKem1024 => (Ecdh::P384, Some(MlKem::MlKem1024), false),
        };
        Parts {
            ecdh,
            mlkem,
            mlkem_first,
        }
    }

    pub const fn client_share_len(self) -> usize {
        let p = self.parts();
        p.ecdh.share_len()
            + match p.mlkem {
                Some(k) => k.ek_len(),
                None => 0,
            }
    }

    pub const fn server_share_len(self) -> usize {
        let p = self.parts();
        p.ecdh.share_len()
            + match p.mlkem {
                Some(k) => k.ct_len(),
                None => 0,
            }
    }

    pub const fn shared_secret_len(self) -> usize {
        let p = self.parts();
        p.ecdh.secret_len()
            + match p.mlkem {
                Some(_) => MLKEM_SECRET_LEN,
                None => 0,
            }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `compose_parts_spec` proves every index in range"
)]
pub fn compose_parts(mlkem_first: bool, ecdh: &[u8], mlkem: &[u8], out: &mut [u8]) -> usize {
    let n = ecdh.len() + mlkem.len();
    assert!(out.len() >= n, "the output holds both parts");
    let (first, second) = if mlkem_first {
        (mlkem, ecdh)
    } else {
        (ecdh, mlkem)
    };
    out[..first.len()].copy_from_slice(first);
    out[first.len()..n].copy_from_slice(second);
    n
}

pub fn split_parts(mlkem_first: bool, ecdh_len: usize, value: &[u8]) -> (&[u8], &[u8]) {
    assert!(value.len() >= ecdh_len, "the value holds the ECDHE part");
    if mlkem_first {
        let (k, e) = value.split_at(value.len() - ecdh_len);
        (e, k)
    } else {
        value.split_at(ecdh_len)
    }
}

pub struct KeyShare<P: Provider> {
    group: NamedGroup,
    ecdh: P::Ecdh,
    kem: Option<P::Kem>,
}

impl<P: Provider> KeyShare<P> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `generate_spec` proves every index in range"
    )]
    pub fn generate(
        p: &P,
        named: NamedGroup,
        out: &mut [u8; MAX_CLIENT_SHARE],
    ) -> Result<(Self, usize), Error> {
        let parts = named.parts();
        let mut e = [0u8; 97];
        let elen = parts.ecdh.share_len();
        let ecdh = p
            .ecdh_generate(parts.ecdh, &mut e[..elen])
            .map_err(|_| Error::Provider)?;
        let Some(params) = parts.mlkem else {
            out[..elen].copy_from_slice(&e[..elen]);
            return Ok((
                Self {
                    group: named,
                    ecdh,
                    kem: None,
                },
                elen,
            ));
        };
        let mut ek = [0u8; 1568];
        let klen = params.ek_len();
        let kem = p
            .kem_generate(params, &mut ek[..klen])
            .map_err(|_| Error::Provider)?;
        let n = compose_parts(parts.mlkem_first, &e[..elen], &ek[..klen], out);
        Ok((
            Self {
                group: named,
                ecdh,
                kem: Some(kem),
            },
            n,
        ))
    }

    pub fn from_parts(named: NamedGroup, ecdh: P::Ecdh, kem: Option<P::Kem>) -> Self {
        assert!(
            kem.is_some() == named.parts().mlkem.is_some(),
            "a hybrid group has its ML-KEM key"
        );
        Self {
            group: named,
            ecdh,
            kem,
        }
    }

    pub fn group(&self) -> NamedGroup {
        self.group
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `agree_spec` proves every index in range"
    )]
    pub fn agree(
        self,
        server_share: &[u8],
        out: &mut [u8; MAX_SHARED_SECRET],
    ) -> Result<usize, Error> {
        let parts = self.group.parts();
        if server_share.len() != self.group.server_share_len() {
            return Err(Error::illegal(Reason::KeyShare));
        }
        let elen = parts.ecdh.share_len();
        let (e, ct) = split_parts(parts.mlkem_first, elen, server_share);
        if parts.ecdh != Ecdh::X25519 && e[0] != 4 {
            return Err(Error::illegal(Reason::KeyShare));
        }
        let mut ss_e = [0u8; 48];
        let slen = parts.ecdh.secret_len();
        let n = self
            .ecdh
            .agree(e, &mut ss_e[..slen])
            .map_err(|_| Error::illegal(Reason::KeyShare))?;
        assert!(n == slen, "the provider writes the curve's secret length");
        if parts.ecdh == Ecdh::X25519 && crate::schedule::ct_equal(&ss_e[..slen], &[0; 32]) {
            return Err(Error::illegal(Reason::ZeroSharedSecret));
        }
        let Some(kem) = self.kem else {
            out[..slen].copy_from_slice(&ss_e[..slen]);
            ct_wipe::Wipe::wipe(&mut ss_e);
            return Ok(slen);
        };
        let mut ss_k = [0u8; MLKEM_SECRET_LEN];
        let decapsulated = kem.decapsulate(ct, &mut ss_k);
        if decapsulated.is_err() {
            ct_wipe::Wipe::wipe(&mut ss_e);
            return Err(Error::Local(
                AlertDescription::InternalError,
                Reason::Decapsulation,
            ));
        }
        let n = compose_parts(parts.mlkem_first, &ss_e[..slen], &ss_k, out);
        ct_wipe::Wipe::wipe(&mut ss_e);
        ct_wipe::Wipe::wipe(&mut ss_k);
        Ok(n)
    }
}
