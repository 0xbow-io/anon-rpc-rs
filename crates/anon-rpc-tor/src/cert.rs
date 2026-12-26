use crate::wire::{Reader, Truncated};

pub(crate) const ED25519_KEY_LEN: usize = 32;
pub(crate) const ED25519_SIGNATURE_LEN: usize = 64;
const CERTIFIED_LEN: usize = 32;
const ED_CERT_VERSION: u8 = 1;
const EXPIRATION_LEN: usize = 4;
const CROSS_CERT_SIGNED_LEN: usize = ED25519_KEY_LEN + EXPIRATION_LEN;
const EXT_SIGNED_WITH_ED25519_KEY: u8 = 4;
const EXT_FLAG_AFFECTS_VALIDATION: u8 = 1;
const SECONDS_PER_HOUR: u64 = 3600;

const _: () = assert!(EXPIRATION_LEN == u32::BITS as usize / 8);
const _: () = assert!(CROSS_CERT_SIGNED_LEN == 36);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum CertType {
    IdentityVSigning = 4,
    SigningVTlsCert = 5,
    SigningVLinkAuth = 6,
    BlindedIdVSigning = 8,
    HsIpVSigning = 9,
    NtorCcIdentity = 10,
    HsIpCcSigning = 11,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertError {
    Malformed,
    WrongVersion,
    WrongType,
    UnknownCriticalExtension,
    SignerMismatch,
    MissingSigner,
    BadSignature,
    Expired,
}

impl From<Truncated> for CertError {
    fn from(_: Truncated) -> Self {
        Self::Malformed
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EdCert<'a> {
    pub cert_type: u8,
    pub(crate) expiration_hours: u32,
    pub key_type: u8,
    pub certified: [u8; CERTIFIED_LEN],
    pub(crate) signed_with: Option<[u8; ED25519_KEY_LEN]>,
    signed: &'a [u8],
    signature: [u8; ED25519_SIGNATURE_LEN],
}

impl<'a> EdCert<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self, CertError> {
        let mut reader = Reader::new(bytes);
        if reader.u8()? != ED_CERT_VERSION {
            return Err(CertError::WrongVersion);
        }
        let cert_type = reader.u8()?;
        let expiration_hours = reader.u32()?;
        let key_type = reader.u8()?;
        let certified = reader.array::<CERTIFIED_LEN>()?;
        let signed_with = read_extensions(&mut reader)?;
        if reader.remaining() != ED25519_SIGNATURE_LEN {
            return Err(CertError::Malformed);
        }
        let signed_len = bytes.len() - ED25519_SIGNATURE_LEN;
        let signed = bytes.get(..signed_len).ok_or(CertError::Malformed)?;
        let signature = reader.array::<ED25519_SIGNATURE_LEN>()?;
        assert!(reader.is_empty());
        assert_eq!(signed.len() + ED25519_SIGNATURE_LEN, bytes.len());
        Ok(Self {
            cert_type,
            expiration_hours,
            key_type,
            certified,
            signed_with,
            signed,
            signature,
        })
    }

    pub(crate) fn of_type(self, expected: CertType) -> Result<Self, CertError> {
        if self.cert_type == expected as u8 {
            Ok(self)
        } else {
            Err(CertError::WrongType)
        }
    }

    pub fn signer(
        &self,
        signer: Option<&[u8; ED25519_KEY_LEN]>,
    ) -> Result<[u8; ED25519_KEY_LEN], CertError> {
        match (signer, &self.signed_with) {
            (Some(known), Some(included)) if known != included => Err(CertError::SignerMismatch),
            (Some(known), _) => Ok(*known),
            (None, Some(included)) => Ok(*included),
            (None, None) => Err(CertError::MissingSigner),
        }
    }

    pub fn verify(&self, signer: &[u8; ED25519_KEY_LEN], now_s: u64) -> Result<(), CertError> {
        if now_s > self.expires_s() {
            return Err(CertError::Expired);
        }
        ed25519::verify_strict(signer, self.signed, &self.signature)
            .map_err(|_| CertError::BadSignature)
    }

    pub fn expires_s(&self) -> u64 {
        u64::from(self.expiration_hours) * SECONDS_PER_HOUR
    }
}

fn read_extensions(reader: &mut Reader<'_>) -> Result<Option<[u8; ED25519_KEY_LEN]>, CertError> {
    let count = reader.u8()?;
    let mut signed_with = None;
    let mut whole = Ok(());
    for _ in 0..count {
        match read_extension(reader) {
            Ok(Some(key)) => signed_with = signed_with.or(Some(key)),
            Ok(None) => {}
            Err(error) => {
                whole = Err(error);
                break;
            }
        }
    }
    whole?;
    Ok(signed_with)
}

fn read_extension(reader: &mut Reader<'_>) -> Result<Option<[u8; ED25519_KEY_LEN]>, CertError> {
    let len = reader.u16()?;
    let kind = reader.u8()?;
    let flags = reader.u8()?;
    let data = reader.take(usize::from(len))?;
    if kind == EXT_SIGNED_WITH_ED25519_KEY {
        let key: [u8; ED25519_KEY_LEN] = data.try_into().map_err(|_| CertError::Malformed)?;
        Ok(Some(key))
    } else if flags & EXT_FLAG_AFFECTS_VALIDATION != 0 {
        Err(CertError::UnknownCriticalExtension)
    } else {
        Ok(None)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CrossCertError {
    Malformed,
    BadSignature,
    Expired,
}

impl From<Truncated> for CrossCertError {
    fn from(_: Truncated) -> Self {
        Self::Malformed
    }
}

pub const CROSS_CERT_PREFIX: &[u8] = b"Tor TLS RSA/Ed25519 cross-certificate";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RsaCrossCert<'a> {
    pub ed25519_key: [u8; ED25519_KEY_LEN],
    pub(crate) expiration_hours: u32,
    signed: &'a [u8],
    pub signature: &'a [u8],
}

impl<'a> RsaCrossCert<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self, CrossCertError> {
        let mut reader = Reader::new(bytes);
        let ed25519_key = reader.array::<ED25519_KEY_LEN>()?;
        let expiration_hours = reader.u32()?;
        let signed = bytes
            .get(..CROSS_CERT_SIGNED_LEN)
            .ok_or(CrossCertError::Malformed)?;
        let len = reader.u8()?;
        let signature = reader.take(usize::from(len))?;
        Ok(Self {
            ed25519_key,
            expiration_hours,
            signed,
            signature,
        })
    }

    pub fn digest(&self) -> [u8; 32] {
        let mut hasher = sha2_hmac::Sha256::new();
        hasher.update(CROSS_CERT_PREFIX);
        hasher.update(self.signed);
        hasher.finalize()
    }

    pub fn expires_s(&self) -> u64 {
        u64::from(self.expiration_hours) * SECONDS_PER_HOUR
    }
}
