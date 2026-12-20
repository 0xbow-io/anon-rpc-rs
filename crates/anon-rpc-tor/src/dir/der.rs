use super::args::{RSA_ID_LEN, object_bytes};

pub(crate) const MODULUS_BITS_MIN: u32 = 1024;
pub(crate) const MODULUS_BITS_MAX: u32 = 4096;
pub(crate) const MODULUS_OCTETS_MAX: usize = MODULUS_BITS_MAX as usize / 8;
pub(crate) const EXPONENT: [u8; 3] = [0x01, 0x00, 0x01];
pub(crate) const RSA_DER_LEN_MAX: usize = 4 + 4 + 1 + MODULUS_OCTETS_MAX + 2 + EXPONENT.len();

const TAG_SEQUENCE: u8 = 0x30;
const TAG_INTEGER: u8 = 0x02;
const LONG_FORM: u8 = 0x80;
const LENGTH_OCTETS_MAX: usize = 4;

const _: () = assert!(MODULUS_BITS_MIN < MODULUS_BITS_MAX);
const _: () = assert!(MODULUS_BITS_MAX.is_multiple_of(8));
const _: () = assert!(RSA_DER_LEN_MAX <= u16::MAX as usize);
const _: () = assert!(LENGTH_OCTETS_MAX <= usize::BITS as usize / 8);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RsaPublicKey {
    der: [u8; RSA_DER_LEN_MAX],
    der_len: u16,
    modulus_start: u16,
    modulus_len: u16,
}

impl RsaPublicKey {
    pub(crate) fn from_object(data: &str) -> Option<Self> {
        let mut der = [0; RSA_DER_LEN_MAX];
        let der_len = object_bytes(data, &mut der)?;
        let input = der.get(..der_len)?;
        let (modulus_start, modulus_len) = parse(input)?;
        Some(Self {
            der,
            der_len: u16::try_from(der_len).ok()?,
            modulus_start: u16::try_from(modulus_start).ok()?,
            modulus_len: u16::try_from(modulus_len).ok()?,
        })
    }

    pub(crate) fn der(&self) -> &[u8] {
        self.der.get(..usize::from(self.der_len)).unwrap_or(&[])
    }

    pub(crate) fn modulus(&self) -> &[u8] {
        let start = usize::from(self.modulus_start);
        self.der
            .get(start..start + usize::from(self.modulus_len))
            .unwrap_or(&[])
    }

    pub(crate) fn identity(&self) -> [u8; RSA_ID_LEN] {
        sha1::sha1(self.der())
    }

    pub(crate) fn verify(&self, data: &[u8], signature: &[u8]) -> bool {
        rsa_verify::PublicKey::new(self.modulus(), &EXPONENT)
            .is_ok_and(|key| rsa_verify::verify_pkcs1v15_unprefixed(&key, data, signature).is_ok())
    }
}

fn parse(der: &[u8]) -> Option<(usize, usize)> {
    let (body, rest) = tlv(der, TAG_SEQUENCE)?;
    if !rest.is_empty() {
        return None;
    }
    let (modulus, after_modulus) = tlv(body, TAG_INTEGER)?;
    let (exponent, rest) = tlv(after_modulus, TAG_INTEGER)?;
    if !rest.is_empty() || exponent != EXPONENT {
        return None;
    }
    let modulus = unsigned(modulus)?;
    let bits = significant_bits(modulus);
    if !(MODULUS_BITS_MIN..=MODULUS_BITS_MAX).contains(&bits) {
        return None;
    }
    if modulus.last().is_none_or(|low| low & 1 == 0) {
        return None;
    }
    let modulus_end = der.len() - after_modulus.len();
    Some((modulus_end - modulus.len(), modulus.len()))
}

fn tlv(input: &[u8], tag: u8) -> Option<(&[u8], &[u8])> {
    let (&found, rest) = input.split_first()?;
    if found != tag {
        return None;
    }
    let (len, rest) = length(rest)?;
    rest.split_at_checked(len)
}

fn length(input: &[u8]) -> Option<(usize, &[u8])> {
    let (&first, rest) = input.split_first()?;
    if first < LONG_FORM {
        return Some((usize::from(first), rest));
    }
    let count = usize::from(first & !LONG_FORM);
    if count == 0 || count > LENGTH_OCTETS_MAX {
        return None;
    }
    let (octets, rest) = rest.split_at_checked(count)?;
    if octets.first() == Some(&0) {
        return None;
    }
    let len = octets
        .iter()
        .fold(0_usize, |len, octet| (len << 8) | usize::from(*octet));
    if len < usize::from(LONG_FORM) {
        return None;
    }
    Some((len, rest))
}

fn unsigned(content: &[u8]) -> Option<&[u8]> {
    match content {
        [] => None,
        [first, ..] if first & LONG_FORM != 0 => None,
        [0, second, ..] if second & LONG_FORM == 0 => None,
        [0, rest @ ..] if !rest.is_empty() => Some(rest),
        _ => Some(content),
    }
}

fn significant_bits(magnitude: &[u8]) -> u32 {
    let Some(start) = magnitude.iter().position(|octet| *octet != 0) else {
        return 0;
    };
    let rest_octets = u32::try_from(magnitude.len() - start - 1).unwrap_or(u32::MAX);
    let first = magnitude.get(start).copied().unwrap_or(0);
    rest_octets
        .saturating_mul(8)
        .saturating_add(8 - first.leading_zeros())
}
