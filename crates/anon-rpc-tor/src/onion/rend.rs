use alloc::vec::Vec;

use crate::onion::keys::KEY_LEN;
use crate::onion::ntor::{HsNtorClient, HsNtorSent, INTRODUCE1_TARGET_LEN, padded_len};
use crate::relay::{LINK_SPECIFIERS_MAX, LinkSpecifier, RELAY_DATA_MAX};
use crate::wire::Reader;

pub const COOKIE_LEN: usize = 20;
pub const LEGACY_KEY_ID_LEN: usize = 20;
pub const AUTH_KEY_TYPE_ED25519: u8 = 2;
pub const ONION_KEY_TYPE_NTOR: u8 = 1;
pub const INTRODUCE1_HEADER_LEN: usize = LEGACY_KEY_ID_LEN + 1 + 2 + KEY_LEN + 1;
pub const ACK_SUCCESS: u16 = 0;
pub const ACK_NOT_RECOGNIZED: u16 = 1;
pub const ACK_BAD_MESSAGE_FORMAT: u16 = 2;
pub const ACK_CANT_RELAY: u16 = 3;

const LINK_SPECIFIER_LEN_MAX: usize = 2 + KEY_LEN;
const PLAINTEXT_LEN_MAX: usize =
    COOKIE_LEN + 1 + 1 + 2 + KEY_LEN + 1 + LINK_SPECIFIERS_MAX * LINK_SPECIFIER_LEN_MAX;
const KEY_LEN_U16: u16 = 32;
const IPV4: u8 = 0;
const IPV6: u8 = 1;
const RSA_ID: u8 = 2;
const ED25519_ID: u8 = 3;

const _: () = assert!(INTRODUCE1_HEADER_LEN == 56);
const _: () = assert!(KEY_LEN_U16 as usize == KEY_LEN);
const _: () = assert!(PLAINTEXT_LEN_MAX <= INTRODUCE1_TARGET_LEN - INTRODUCE1_HEADER_LEN - 64);
const _: () = assert!(INTRODUCE1_TARGET_LEN <= RELAY_DATA_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RendError {
    Malformed,
    TooManyLinkSpecifiers,
    LinkSpecifierTooLong,
    MissingEd25519Id,
    DuplicateEd25519Id,
    MissingRsaId,
    DuplicateRsaId,
    MissingIpv4,
    ImpossibleIds,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AckStatus {
    Success,
    NotRecognized,
    BadMessageFormat,
    CantRelay,
    Unknown(u16),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RendezvousPoint<'a> {
    pub onion_key: [u8; KEY_LEN],
    pub link_specifiers: &'a [LinkSpecifier],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntroTarget {
    pub ed_id: [u8; 32],
    pub rsa_id: [u8; 20],
    pub link_specifiers: Vec<LinkSpecifier>,
}

pub fn introduce1_header(auth_key: &[u8; KEY_LEN]) -> [u8; INTRODUCE1_HEADER_LEN] {
    let mut header = [0u8; INTRODUCE1_HEADER_LEN];
    let fields = header.get_mut(LEGACY_KEY_ID_LEN..).unwrap_or_default();
    let (kind, rest) = fields.split_at_mut(1);
    kind.fill(AUTH_KEY_TYPE_ED25519);
    let (len, rest) = rest.split_at_mut(2);
    len.copy_from_slice(&KEY_LEN_U16.to_be_bytes());
    let (key, extensions) = rest.split_at_mut(KEY_LEN);
    key.copy_from_slice(auth_key);
    extensions.fill(0);
    header
}

fn link_specifier_order(specifier: &LinkSpecifier) -> u8 {
    match specifier {
        LinkSpecifier::Ipv4(..) => 0,
        LinkSpecifier::RsaId(_) => 1,
        LinkSpecifier::Ed25519Id(_) => 2,
        LinkSpecifier::Ipv6(..) => 3,
        LinkSpecifier::Unrecognized(..) => 4,
    }
}

fn write_link_specifier(specifier: &LinkSpecifier, out: &mut Vec<u8>) {
    let (kind, address, port): (u8, &[u8], Option<u16>) = match specifier {
        LinkSpecifier::Ipv4(address, port) => (IPV4, address, Some(*port)),
        LinkSpecifier::Ipv6(address, port) => (IPV6, address, Some(*port)),
        LinkSpecifier::RsaId(id) => (RSA_ID, id, None),
        LinkSpecifier::Ed25519Id(id) => (ED25519_ID, id, None),
        LinkSpecifier::Unrecognized(kind, body) => (*kind, body, None),
    };
    let port = port.map(u16::to_be_bytes);
    let body_len = address.len() + port.map_or(0, |port| port.len());
    out.push(kind);
    out.push(u8::try_from(body_len).unwrap_or(u8::MAX));
    out.extend_from_slice(address);
    if let Some(port) = port {
        out.extend_from_slice(&port);
    }
}

pub fn introduce1_plaintext(
    cookie: &[u8; COOKIE_LEN],
    rendezvous: &RendezvousPoint<'_>,
    out: &mut Vec<u8>,
) -> Result<(), RendError> {
    let count = u8::try_from(rendezvous.link_specifiers.len())
        .ok()
        .filter(|&count| usize::from(count) <= LINK_SPECIFIERS_MAX)
        .ok_or(RendError::TooManyLinkSpecifiers)?;
    let mut ordered: [Option<&LinkSpecifier>; LINK_SPECIFIERS_MAX] = [None; LINK_SPECIFIERS_MAX];
    for (slot, specifier) in ordered.iter_mut().zip(rendezvous.link_specifiers) {
        *slot = Some(specifier);
    }
    if rendezvous
        .link_specifiers
        .iter()
        .any(|specifier| matches!(specifier, LinkSpecifier::Unrecognized(_, body) if 2 + body.len() > LINK_SPECIFIER_LEN_MAX))
    {
        return Err(RendError::LinkSpecifierTooLong);
    }
    ordered.sort_by_key(|slot| slot.map_or(u8::MAX, link_specifier_order));
    out.extend_from_slice(cookie);
    out.push(0);
    out.push(ONION_KEY_TYPE_NTOR);
    out.extend_from_slice(&KEY_LEN_U16.to_be_bytes());
    out.extend_from_slice(&rendezvous.onion_key);
    out.push(count);
    for specifier in ordered.iter().flatten() {
        write_link_specifier(specifier, out);
    }
    Ok(())
}

pub fn introduce1(
    client: HsNtorClient,
    auth_key: &[u8; KEY_LEN],
    cookie: &[u8; COOKIE_LEN],
    rendezvous: &RendezvousPoint<'_>,
) -> Result<(Vec<u8>, HsNtorSent), RendError> {
    let header = introduce1_header(auth_key);
    let mut plaintext = Vec::new();
    introduce1_plaintext(cookie, rendezvous, &mut plaintext)?;
    let target_len = padded_len(header.len());
    assert!(plaintext.len() <= target_len);
    plaintext.resize(target_len, 0);
    let mut body = Vec::new();
    body.extend_from_slice(&header);
    let sent = client.encrypt(&header, &plaintext, &mut body);
    plaintext.fill(0);
    assert_eq!(body.len(), INTRODUCE1_TARGET_LEN);
    Ok((body, sent))
}

pub fn introduce_ack(body: &[u8]) -> Result<AckStatus, RendError> {
    let mut reader = Reader::new(body);
    let status = reader.u16().map_err(|_| RendError::Malformed)?;
    let extensions = reader.u8().map_err(|_| RendError::Malformed)?;
    for _ in 0..extensions {
        reader.u8().map_err(|_| RendError::Malformed)?;
        let len = reader.u8().map_err(|_| RendError::Malformed)?;
        reader
            .take(usize::from(len))
            .map_err(|_| RendError::Malformed)?;
    }
    Ok(match status {
        ACK_SUCCESS => AckStatus::Success,
        ACK_NOT_RECOGNIZED => AckStatus::NotRecognized,
        ACK_BAD_MESSAGE_FORMAT => AckStatus::BadMessageFormat,
        ACK_CANT_RELAY => AckStatus::CantRelay,
        other => AckStatus::Unknown(other),
    })
}

pub fn intro_target(link_specifiers: &[u8]) -> Result<IntroTarget, RendError> {
    let mut reader = Reader::new(link_specifiers);
    let count = reader.u8().map_err(|_| RendError::Malformed)?;
    let mut specifiers = Vec::new();
    for _ in 0..count {
        let kind = reader.u8().map_err(|_| RendError::Malformed)?;
        let len = reader.u8().map_err(|_| RendError::Malformed)?;
        let body = reader
            .take(usize::from(len))
            .map_err(|_| RendError::Malformed)?;
        specifiers.push(link_specifier(kind, body)?);
    }
    if !reader.is_empty() {
        return Err(RendError::Malformed);
    }
    let mut ed_ids = specifiers.iter().filter_map(|specifier| match specifier {
        LinkSpecifier::Ed25519Id(id) => Some(*id),
        _ => None,
    });
    let ed_id = match (ed_ids.next(), ed_ids.next()) {
        (Some(id), None) => id,
        (None, _) => return Err(RendError::MissingEd25519Id),
        (Some(_), Some(_)) => return Err(RendError::DuplicateEd25519Id),
    };
    let mut rsa_ids = specifiers.iter().filter_map(|specifier| match specifier {
        LinkSpecifier::RsaId(id) => Some(*id),
        _ => None,
    });
    let rsa_id = match (rsa_ids.next(), rsa_ids.next()) {
        (Some(id), None) => id,
        (None, _) => return Err(RendError::MissingRsaId),
        (Some(_), Some(_)) => return Err(RendError::DuplicateRsaId),
    };
    if !specifiers
        .iter()
        .any(|specifier| matches!(specifier, LinkSpecifier::Ipv4(..)))
    {
        return Err(RendError::MissingIpv4);
    }
    Ok(IntroTarget {
        ed_id,
        rsa_id,
        link_specifiers: specifiers,
    })
}

fn link_specifier(kind: u8, body: &[u8]) -> Result<LinkSpecifier, RendError> {
    let port = |bytes: &[u8]| -> Result<u16, RendError> {
        let pair: [u8; 2] = bytes.try_into().map_err(|_| RendError::Malformed)?;
        Ok(u16::from_be_bytes(pair))
    };
    Ok(match kind {
        IPV4 => {
            let (address, rest) = body.split_first_chunk::<4>().ok_or(RendError::Malformed)?;
            LinkSpecifier::Ipv4(*address, port(rest)?)
        }
        IPV6 => {
            let (address, rest) = body.split_first_chunk::<16>().ok_or(RendError::Malformed)?;
            LinkSpecifier::Ipv6(*address, port(rest)?)
        }
        RSA_ID => LinkSpecifier::RsaId(body.try_into().map_err(|_| RendError::Malformed)?),
        ED25519_ID => LinkSpecifier::Ed25519Id(body.try_into().map_err(|_| RendError::Malformed)?),
        _ => LinkSpecifier::Unrecognized(kind, body.to_vec()),
    })
}
