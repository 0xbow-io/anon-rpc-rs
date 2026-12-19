use aws_lc_rs::signature::{Ed25519KeyPair, KeyPair};

use crate::input::Input;

pub mod tag {
    pub const BOOLEAN: u8 = 0x01;
    pub const INTEGER: u8 = 0x02;
    pub const BIT_STRING: u8 = 0x03;
    pub const OCTET_STRING: u8 = 0x04;
    pub const OID: u8 = 0x06;
    pub const UTF8_STRING: u8 = 0x0c;
    pub const PRINTABLE_STRING: u8 = 0x13;
    pub const UTC_TIME: u8 = 0x17;
    pub const GENERALIZED_TIME: u8 = 0x18;
    pub const SEQUENCE: u8 = 0x30;
    pub const SET: u8 = 0x31;
}

pub fn tlv(tag: u8, contents: &[u8]) -> Vec<u8> {
    let mut out = vec![tag];
    let len = contents.len();
    if len < 0x80 {
        out.push(u8::try_from(len).expect("short form"));
    } else {
        let octets = len.to_be_bytes();
        let skip = octets.iter().take_while(|&&b| b == 0).count();
        out.push(0x80 | u8::try_from(octets.len() - skip).expect("at most 8"));
        out.extend(&octets[skip..]);
    }
    out.extend(contents);
    out
}

fn seq(parts: &[Vec<u8>]) -> Vec<u8> {
    tlv(tag::SEQUENCE, &parts.concat())
}

const OID_CN: &[u8] = &[0x55, 0x04, 0x03];
const OID_O: &[u8] = &[0x55, 0x04, 0x0a];
const OID_ED25519: &[u8] = &[0x2b, 0x65, 0x70];
const OID_BASIC_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x13];
const OID_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x0f];
const OID_EXT_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x25];
const OID_SAN: &[u8] = &[0x55, 0x1d, 0x11];
const OID_NAME_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x1e];
const OID_SERVER_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01];
const OID_CLIENT_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x02];
const OID_UNKNOWN: &[u8] = &[0x69, 0x83, 0x8a, 0x5c, 0x01];

pub const NOW_UNIX: u64 = 1_780_272_000;

const NAMES: [&str; 5] = [
    "Root CA",
    "Issuing CA 1",
    "Issuing CA 2",
    "Issuing CA 3",
    "leaf",
];

pub const DNS_NAMES: [&str; 6] = [
    "example.com",
    "www.example.com",
    "*.example.com",
    "example.org",
    "a.b.example.com",
    "EXAMPLE.com",
];
pub const IP: [u8; 4] = [192, 0, 2, 1];

#[derive(Clone, Copy, Debug, Default)]
pub struct Profile {
    pub version: u8,
    pub name_form: u8,
    pub validity: u8,
    pub basic_constraints: u8,
    pub key_usage: u8,
    pub ext_key_usage: u8,
    pub san: u8,
    pub name_constraints: u8,
    pub unknown_critical: bool,
    pub wrong_key: bool,
}

impl Profile {
    pub fn read(input: &mut Input<'_>) -> Self {
        let rare = |input: &mut Input<'_>, n: u8| match input.byte() {
            b if b < 230 => 0,
            b => 1 + (b - 230) % n,
        };
        Self {
            version: rare(input, 2),
            name_form: rare(input, 3),
            validity: rare(input, 3),
            basic_constraints: rare(input, 4),
            key_usage: match input.byte() {
                b if b < 160 => 1,
                b => b % 4,
            },
            ext_key_usage: match input.byte() {
                b if b < 160 => 1,
                b => b % 3,
            },
            san: input.byte() % u8::try_from(DNS_NAMES.len() + 1).expect("small"),
            name_constraints: rare(input, 3),
            unknown_critical: input.byte() > 245,
            wrong_key: input.byte() > 245,
        }
    }
}

pub fn key(i: usize) -> Ed25519KeyPair {
    let seed = [u8::try_from(i + 1).expect("small"); 32];
    Ed25519KeyPair::from_seed_unchecked(&seed).expect("a 32-octet seed")
}

fn name(position: usize, form: u8) -> Vec<u8> {
    let text = NAMES[position];
    let cn = |t: u8, s: &str| seq(&[tlv(tag::OID, OID_CN), tlv(t, s.as_bytes())]);
    let atv = match form {
        1 => cn(tag::UTF8_STRING, text),
        2 => cn(tag::PRINTABLE_STRING, &text.to_uppercase()),
        _ => cn(tag::PRINTABLE_STRING, text),
    };
    let mut rdns = vec![tlv(tag::SET, &atv)];
    if form == 3 {
        let org = seq(&[tlv(tag::OID, OID_O), tlv(tag::PRINTABLE_STRING, b"Example")]);
        rdns.insert(0, tlv(tag::SET, &org));
    }
    seq(&rdns)
}

fn time(form: u8, offset_days: i64) -> Vec<u8> {
    let year = 2026 + offset_days / 365;
    let tail = "0601000000Z";
    if form == 3 {
        tlv(tag::GENERALIZED_TIME, format!("{year}{tail}").as_bytes())
    } else {
        tlv(tag::UTC_TIME, format!("{:02}{tail}", year % 100).as_bytes())
    }
}

fn validity(form: u8) -> Vec<u8> {
    let (from, to) = match form {
        1 => (-3 * 365, -365),
        2 => (365, 3 * 365),
        _ => (-365, 365),
    };
    seq(&[time(form, from), time(form, to)])
}

fn extension(oid: &[u8], critical: bool, value: &[u8]) -> Vec<u8> {
    let mut parts = vec![tlv(tag::OID, oid)];
    if critical {
        parts.push(tlv(tag::BOOLEAN, &[0xff]));
    }
    parts.push(tlv(tag::OCTET_STRING, value));
    seq(&parts)
}

fn basic_constraints(p: &Profile, ca: bool) -> Option<Vec<u8>> {
    let value = match (p.basic_constraints, ca) {
        (1, _) => return None,
        (2, _) => seq(&[tlv(tag::BOOLEAN, &[0x00])]),
        (3, true) => seq(&[tlv(tag::BOOLEAN, &[0xff]), tlv(tag::INTEGER, &[0])]),
        (4, false) | (_, true) => seq(&[tlv(tag::BOOLEAN, &[0xff])]),
        (_, false) => return None,
    };
    Some(extension(OID_BASIC_CONSTRAINTS, true, &value))
}

fn key_usage(p: &Profile, ca: bool) -> Option<Vec<u8>> {
    let bits: &[u8] = match (p.key_usage, ca) {
        (0, _) => return None,
        (1, true) | (3, _) => &[0x02, 0x04],
        (1, false) | (2, _) => &[0x07, 0x80],
        _ => unreachable!("four choices"),
    };
    Some(extension(OID_KEY_USAGE, true, &tlv(tag::BIT_STRING, bits)))
}

fn ext_key_usage(p: &Profile) -> Option<Vec<u8>> {
    let oid = match p.ext_key_usage {
        1 => OID_SERVER_AUTH,
        2 => OID_CLIENT_AUTH,
        _ => return None,
    };
    Some(extension(
        OID_EXT_KEY_USAGE,
        false,
        &seq(&[tlv(tag::OID, oid)]),
    ))
}

fn san(p: &Profile) -> Vec<u8> {
    let general_name = match DNS_NAMES.get(usize::from(p.san)) {
        Some(d) => tlv(0x82, d.as_bytes()),
        None => tlv(0x87, &IP),
    };
    extension(OID_SAN, false, &seq(&[general_name]))
}

fn name_constraints(p: &Profile) -> Option<Vec<u8>> {
    let (list, base) = match p.name_constraints {
        1 => (0xa0, "example.com"),
        2 => (0xa1, "example.com"),
        3 => (0xa0, "example.org"),
        _ => return None,
    };
    let subtree = seq(&[tlv(0x82, base.as_bytes())]);
    Some(extension(
        OID_NAME_CONSTRAINTS,
        true,
        &seq(&[tlv(list, &subtree)]),
    ))
}

fn extensions(p: &Profile, ca: bool) -> Vec<u8> {
    let mut exts: Vec<Vec<u8>> = Vec::new();
    exts.extend(basic_constraints(p, ca));
    exts.extend(key_usage(p, ca));
    exts.extend(ext_key_usage(p));
    if ca {
        exts.extend(name_constraints(p));
    } else {
        exts.push(san(p));
    }
    if p.unknown_critical {
        exts.push(extension(OID_UNKNOWN, true, &tlv(tag::OCTET_STRING, b"")));
    }
    tlv(0xa3, &seq(&exts))
}

pub fn certificate(position: usize, issuer: usize, p: &Profile, issuer_form: u8) -> Vec<u8> {
    let ca = position < NAMES.len() - 1;
    let alg = seq(&[tlv(tag::OID, OID_ED25519)]);
    let subject_key = key(position);
    let mut spki_bits = vec![0];
    spki_bits.extend(subject_key.public_key().as_ref());
    let spki = seq(&[alg.clone(), tlv(tag::BIT_STRING, &spki_bits)]);
    let mut tbs = Vec::new();
    match p.version {
        1 => {}
        2 => tbs.push(tlv(0xa0, &tlv(tag::INTEGER, &[0]))),
        _ => tbs.push(tlv(0xa0, &tlv(tag::INTEGER, &[2]))),
    }
    tbs.push(tlv(
        tag::INTEGER,
        &[u8::try_from(position + 1).expect("small")],
    ));
    tbs.push(alg.clone());
    tbs.push(name(issuer, issuer_form));
    tbs.push(validity(p.validity));
    tbs.push(name(position, p.name_form));
    tbs.push(spki);
    if p.version != 1 {
        tbs.push(extensions(p, ca));
    }
    let tbs = seq(&tbs);
    let signer = key(if p.wrong_key { position + 7 } else { issuer });
    let mut sig_bits = vec![0];
    sig_bits.extend(signer.sign(&tbs).as_ref());
    seq(&[tbs, alg, tlv(tag::BIT_STRING, &sig_bits)])
}
