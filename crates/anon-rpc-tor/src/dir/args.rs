use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::str::FromStr;

use ct_base64::Alphabet;

use super::lex::{Args, Item};
use super::{PARAMS_MAX, ParseError};

pub(crate) const RSA_ID_LEN: usize = 20;
const B64_GROUP_CHARS: usize = 4;
const B64_GROUP_BYTES: usize = 3;

pub(crate) fn next<'a>(args: &mut Args<'a>, field: &'static str) -> Result<&'a str, ParseError> {
    args.next_arg().ok_or(ParseError::MissingArgument(field))
}

pub(crate) fn parse<T: FromStr>(args: &mut Args<'_>, field: &'static str) -> Result<T, ParseError> {
    next(args, field)?
        .parse()
        .map_err(|_| ParseError::InvalidArgument(field))
}

pub(crate) fn no_extra(args: &mut Args<'_>, keyword: &'static str) -> Result<(), ParseError> {
    if args.is_empty() {
        Ok(())
    } else {
        Err(ParseError::ExtraArgument(keyword))
    }
}

pub(crate) fn no_object(item: &Item<'_>, keyword: &'static str) -> Result<(), ParseError> {
    match item.object {
        Some(_) => Err(ParseError::UnexpectedObject(keyword)),
        None => Ok(()),
    }
}

pub(crate) fn object<'a>(
    item: &Item<'a>,
    keyword: &'static str,
    labels: &[&str],
) -> Result<&'a str, ParseError> {
    let object = item.object.ok_or(ParseError::MissingObject(keyword))?;
    if !labels.contains(&object.label) {
        return Err(ParseError::ObjectLabel(keyword));
    }
    Ok(object.data)
}

pub(crate) fn object_bytes(data: &str, out: &mut [u8]) -> Option<usize> {
    let text: Vec<u8> = data.bytes().filter(|byte| *byte != b'\n').collect();
    let bytes = ct_base64::decode(&text, Alphabet::Standard).ok()?;
    let copied = bytes.len().min(out.len());
    if let (Some(slots), Some(decoded)) = (out.get_mut(..copied), bytes.get(..copied)) {
        slots.copy_from_slice(decoded);
    }
    Some(bytes.len())
}

pub(crate) fn hex_digit(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

pub(crate) fn fingerprint(text: &str) -> Option<[u8; RSA_ID_LEN]> {
    let (pairs, rest) = text.as_bytes().as_chunks::<2>();
    if pairs.len() != RSA_ID_LEN || !rest.is_empty() {
        return None;
    }
    let mut out = [0; RSA_ID_LEN];
    for (slot, [high, low]) in out.iter_mut().zip(pairs) {
        *slot = (hex_digit(*high)? << 4) | hex_digit(*low)?;
    }
    Some(out)
}

pub(crate) fn is_hex_bytes(text: &str) -> bool {
    text.len().is_multiple_of(2) && text.bytes().all(|byte| byte.is_ascii_hexdigit())
}

pub(crate) fn b64_fixed<const N: usize>(text: &str) -> Option<[u8; N]> {
    if text.len() > N.div_ceil(B64_GROUP_BYTES) * B64_GROUP_CHARS {
        return None;
    }
    ct_base64::decode_padding_optional(text.as_bytes())
        .ok()?
        .try_into()
        .ok()
}

pub(crate) fn b64_unpadded_fixed<const N: usize>(text: &str) -> Option<[u8; N]> {
    if text.len() > N.div_ceil(B64_GROUP_BYTES) * B64_GROUP_CHARS {
        return None;
    }
    ct_base64::decode(text.as_bytes(), Alphabet::StandardUnpadded)
        .ok()?
        .try_into()
        .ok()
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Params<'a> {
    values: BTreeMap<&'a str, i32>,
}

impl<'a> Params<'a> {
    pub fn get(&self, name: &str) -> Option<i32> {
        self.values.get(name).copied()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&'a str, i32)> + '_ {
        self.values.iter().map(|(name, value)| (*name, *value))
    }

    pub(crate) fn parse(text: &'a str, field: &'static str) -> Result<Self, ParseError> {
        Ok(Self {
            values: param_values(text, field)?,
        })
    }
}

pub(crate) fn param_values<'a, T: FromStr>(
    text: &'a str,
    field: &'static str,
) -> Result<BTreeMap<&'a str, T>, ParseError> {
    let mut values = BTreeMap::new();
    for pair in text.split(' ').filter(|pair| !pair.is_empty()) {
        let (name, value) = pair
            .split_once('=')
            .ok_or(ParseError::InvalidArgument(field))?;
        let value = value
            .parse()
            .map_err(|_| ParseError::InvalidArgument(field))?;
        values.insert(name, value);
        if values.len() > PARAMS_MAX {
            return Err(ParseError::TooMany(field));
        }
    }
    Ok(values)
}
