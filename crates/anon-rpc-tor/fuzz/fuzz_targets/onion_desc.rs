#![no_main]

use std::time::{Duration, SystemTime, UNIX_EPOCH};

use anon_rpc_tor::onion::desc::{DescError, Middle, Outer, decode};
use anon_rpc_tor::onion::inner::Inner;
use anon_rpc_tor::onion::keys::Blinded;
use libfuzzer_sys::fuzz_target;
use tor_bytes::Writer;
use tor_checkable::{SelfSigned, Timebound};
use tor_error::HasKind;
use tor_hscrypto::Subcredential;
use tor_hscrypto::pk::HsBlindId;
use tor_netdoc::doc::hsdesc::{HsDesc, HsDescInner, HsDescMiddle, HsDescOuter};

const HSDESC1: &str = include_str!("../../tests/vectors/onion/hsdesc1.txt");
const HSDESC1_BLINDED: [u8; 32] = [
    0x43, 0xcc, 0x0d, 0x62, 0xfc, 0x62, 0x52, 0xf5, 0x78, 0x70, 0x5c, 0xa6, 0x45, 0xa4, 0x61, 0x09,
    0xe2, 0x65, 0x29, 0x03, 0x43, 0xb1, 0x13, 0x7e, 0x90, 0x18, 0x97, 0x44, 0xb2, 0x0b, 0x3f, 0x2d,
];
const HSDESC1_SUBCREDENTIAL: [u8; 32] = [
    0x78, 0x21, 0x0a, 0x0d, 0x2c, 0x72, 0xbb, 0x7a, 0x0c, 0xaf, 0x60, 0x6b, 0xcd, 0x93, 0x8b, 0x9a,
    0x36, 0x96, 0x89, 0x4f, 0xdd, 0xdb, 0xc3, 0xb8, 0x7d, 0x42, 0x47, 0x53, 0xa7, 0xe3, 0xdf, 0x37,
];
const HSDESC1_NOW_S: u64 = 1_674_529_200;
const NOW_SPREAD_S: u64 = 4 * 86_400;
const CONSENSUS_SENDME_INC: u8 = 31;

fn epoch_s(when: SystemTime) -> u64 {
    when.duration_since(UNIX_EPOCH)
        .expect("after the epoch")
        .as_secs()
}

fuzz_target!(|data: &[u8]| {
    let Some((&which, body)) = data.split_first() else {
        return;
    };
    match which % 4 {
        0 => outer(body),
        1 => middle(body),
        2 => inner(body),
        _ => pipeline(body),
    }
});

fn outer(body: &[u8]) {
    let Ok(text) = std::str::from_utf8(body) else {
        return;
    };
    let ours = Outer::parse(text);
    let arti = HsDescOuter::parse(text);
    assert_eq!(
        ours.is_ok(),
        arti.is_ok(),
        "{:?} {:?}",
        ours.as_ref().err(),
        arti.as_ref().err()
    );
    let (Ok(ours), Ok(arti)) = (ours, arti) else {
        return;
    };
    let arti_valid = arti.check_signature().is_ok();
    if ours.verify().is_some() {
        assert!(arti_valid);
    }
    let blinded = HsBlindId::from(ours.blinded_key);
    let other = HsBlindId::from([!ours.blinded_key[0]; 32]);
    assert!(HsDesc::parse(text, &blinded).is_ok());
    assert!(HsDesc::parse(text, &other).is_err());
}

fn middle(body: &[u8]) {
    let Ok(text) = std::str::from_utf8(body) else {
        return;
    };
    let ours = Middle::parse(text);
    let arti = HsDescMiddle::parse(text);
    assert_eq!(
        ours.is_ok(),
        arti.is_ok(),
        "{:?} {:?}",
        ours.as_ref().err(),
        arti.as_ref().err()
    );
}

fn inner(body: &[u8]) {
    let Ok(text) = std::str::from_utf8(body) else {
        return;
    };
    let ours = Inner::parse(text);
    let arti = HsDescInner::parse(text);
    assert_eq!(
        ours.is_ok(),
        arti.is_ok(),
        "{:?} {:?}",
        ours.as_ref().err(),
        arti.as_ref().err()
    );
    let (Ok(ours), Ok((signing_key, arti))) = (ours, arti) else {
        return;
    };
    assert_eq!(
        signing_key.map(|key| <[u8; 32]>::try_from(key.as_bytes()).expect("32 bytes")),
        Some(ours.signing_key)
    );
    let expires = arti.bounds().end().map(epoch_s);
    assert_eq!(expires, Some(ours.expires_s));
    let (arti, _) = arti.dangerously_into_parts();
    if ours.certs_verify() {
        assert!(arti.check_signature().is_ok());
    }
}

fn edited(body: &[u8]) -> (String, u64) {
    let (now, edits) = body
        .split_first_chunk::<2>()
        .map_or((0, body), |(now, rest)| {
            (u64::from(u16::from_be_bytes(*now)), rest)
        });
    let now_s = HSDESC1_NOW_S - NOW_SPREAD_S / 2 + now * NOW_SPREAD_S / u64::from(u16::MAX);
    let mut text = HSDESC1.as_bytes().to_vec();
    for chunk in edits.chunks(4).take(8) {
        let [high, low, op, value] = *chunk else {
            break;
        };
        let at = usize::from(u16::from_be_bytes([high, low])) % text.len();
        match op % 3 {
            0 => text[at] = value,
            1 => {
                text.remove(at);
            }
            _ => text.insert(at, value),
        }
    }
    (String::from_utf8_lossy(&text).into_owned(), now_s)
}

fn pipeline(body: &[u8]) {
    let (text, now_s) = edited(body);
    let blinded = Blinded {
        key: HSDESC1_BLINDED,
        subcredential: HSDESC1_SUBCREDENTIAL,
    };
    let ours = decode(text.as_bytes(), &blinded, now_s, CONSENSUS_SENDME_INC);
    let now = UNIX_EPOCH + Duration::from_secs(now_s);
    let arti = HsDesc::parse_decrypt_validate(
        &text,
        &HSDESC1_BLINDED.into(),
        &Subcredential::from(HSDESC1_SUBCREDENTIAL),
        None,
    )
    .map_err(|error| format!("{:?}", error.kind()))
    .and_then(|desc| {
        desc.check_valid_at(&now)
            .map_err(|_| "OnionServiceProtocolViolation".to_owned())?;
        Ok(desc.dangerously_assume_timely())
    });
    let arti = arti.and_then(|desc| match desc.flow_control() {
        Some((_, inc)) if u8::from(inc).abs_diff(CONSENSUS_SENDME_INC) > 1 => {
            Err("OnionServiceProtocolViolation".to_owned())
        }
        _ => Ok(desc),
    });
    match (&ours, &arti) {
        (Err(ours), Err(arti)) => assert_eq!(ours.kind().name(), arti, "{ours:?}"),
        (Ok(ours), Ok(arti)) => same_descriptor(ours, arti),
        _ => panic!("{:?} {:?}", ours.as_ref().err(), arti.as_ref().err()),
    }
    if let Err(DescError::OuterParsing(_)) = ours {
        assert!(HsDescOuter::parse(&text).is_err());
    }
}

fn same_descriptor(ours: &anon_rpc_tor::onion::desc::Descriptor, arti: &HsDesc) {
    assert_eq!(ours.revision, u64::from(arti.revision()));
    assert_eq!(ours.single_onion_service, arti.is_single_onion_service());
    assert_eq!(
        ours.sendme_inc,
        arti.flow_control().map(|(_, inc)| u8::from(inc))
    );
    assert_eq!(ours.intro_points.len(), arti.intro_points().len());
    for (ours, arti) in ours.intro_points.iter().zip(arti.intro_points()) {
        let mut specifiers = Vec::new();
        specifiers.write_u8(u8::try_from(arti.link_specifiers().len()).expect("at most 255"));
        for specifier in arti.link_specifiers() {
            specifiers.write(specifier).expect("encodes");
        }
        assert_eq!(ours.link_specifiers, specifiers);
        assert_eq!(&ours.onion_key, arti.ipt_ntor_key().as_bytes());
        assert_eq!(&ours.auth_key, arti.ipt_sid_key().as_bytes());
        assert_eq!(&ours.enc_key, arti.svc_ntor_key().as_bytes());
    }
}
