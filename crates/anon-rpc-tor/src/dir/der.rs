use super::args::{RSA_ID_LEN, byte_at, object_bytes};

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
        match self.der.get(..usize::from(self.der_len)) {
            Some(der) => der,
            None => self.der.as_slice(),
        }
    }

    pub(crate) fn modulus(&self) -> &[u8] {
        let start = usize::from(self.modulus_start);
        match self.der.get(start..start + usize::from(self.modulus_len)) {
            Some(modulus) => modulus,
            None => self.der.as_slice(),
        }
    }

    pub(crate) fn identity(&self) -> [u8; RSA_ID_LEN] {
        sha1::sha1(self.der())
    }

    pub(crate) fn verify(&self, data: &[u8], signature: &[u8]) -> bool {
        let exponent = EXPONENT;
        match rsa_verify::PublicKey::new(self.modulus(), &exponent) {
            Ok(key) => rsa_verify::verify_pkcs1v15_unprefixed(&key, data, signature).is_ok(),
            Err(_) => false,
        }
    }
}

fn parse(der: &[u8]) -> Option<(usize, usize)> {
    let (body_start, body_end) = tlv(der, 0, TAG_SEQUENCE)?;
    if body_end != der.len() {
        return None;
    }
    let (modulus_start, modulus_end) = tlv(der, body_start, TAG_INTEGER)?;
    let (exponent_start, exponent_end) = tlv(der, modulus_end, TAG_INTEGER)?;
    if exponent_end != der.len() || !is_exponent(der, exponent_start, exponent_end) {
        return None;
    }
    let start = unsigned(der, modulus_start, modulus_end)?;
    let modulus = der.get(start..modulus_end)?;
    let bits = significant_bits(modulus);
    if !matches!(bits, MODULUS_BITS_MIN..=MODULUS_BITS_MAX) {
        return None;
    }
    let low = modulus.last()?;
    if low & 1 == 0 {
        return None;
    }
    Some((start, modulus_end - start))
}

fn is_exponent(der: &[u8], start: usize, end: usize) -> bool {
    end - start == EXPONENT.len()
        && byte_at(der, start) == Some(0x01)
        && byte_at(der, start + 1) == Some(0x00)
        && byte_at(der, start + 2) == Some(0x01)
}

fn tlv(der: &[u8], at: usize, tag: u8) -> Option<(usize, usize)> {
    if byte_at(der, at) != Some(tag) {
        return None;
    }
    let (len, start) = length(der, at + 1)?;
    if len > der.len() - start {
        return None;
    }
    Some((start, start + len))
}

fn length(der: &[u8], at: usize) -> Option<(usize, usize)> {
    let first = byte_at(der, at)?;
    if first < LONG_FORM {
        return Some((usize::from(first), at + 1));
    }
    let count = usize::from(first & !LONG_FORM);
    if count == 0 || count > LENGTH_OCTETS_MAX || count > der.len() - (at + 1) {
        return None;
    }
    if byte_at(der, at + 1) == Some(0) {
        return None;
    }
    let mut len: usize = 0;
    let mut index = 0;
    // Bound: at most LENGTH_OCTETS_MAX passes.
    while index < count {
        if let Some(octet) = byte_at(der, at + 1 + index) {
            len = (len << 8) | usize::from(octet);
        }
        index += 1;
    }
    if len < usize::from(LONG_FORM) {
        return None;
    }
    Some((len, at + 1 + count))
}

fn unsigned(der: &[u8], start: usize, end: usize) -> Option<usize> {
    if start >= end {
        return None;
    }
    let first = byte_at(der, start)?;
    if first & LONG_FORM != 0 {
        return None;
    }
    if first != 0 || end - start == 1 {
        return Some(start);
    }
    match byte_at(der, start + 1) {
        Some(second) => {
            if second & LONG_FORM == 0 {
                None
            } else {
                Some(start + 1)
            }
        }
        None => Some(start),
    }
}

fn significant_bits(magnitude: &[u8]) -> u32 {
    let mut start = 0;
    // Bound: at most `magnitude.len()` passes.
    while start < magnitude.len() && byte_at(magnitude, start) == Some(0) {
        start += 1;
    }
    let Some(first) = byte_at(magnitude, start) else {
        return 0;
    };
    let rest_octets = u32::try_from(magnitude.len() - start - 1).unwrap_or(u32::MAX);
    rest_octets
        .saturating_mul(8)
        .saturating_add(8 - first.leading_zeros())
}
