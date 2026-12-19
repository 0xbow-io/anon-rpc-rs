#![no_main]

use anon_rpc_tor::dir::{FamilyId, Microdesc, ParseError, PortPolicy, microdescs};
use dir_common::ruled_divergence;
use libfuzzer_sys::fuzz_target;
use tor_netdoc::doc::microdesc::{Microdesc as ArtiMicrodesc, MicrodescIntroItem};
use tor_netdoc::parse2::{self, ParseInput};
use tor_netdoc::types::family::HappyFamilyId;
use tor_netdoc::types::policy::PortPolicy as ArtiPolicy;

fuzz_target!(|data: &[u8]| {
    let text = String::from_utf8_lossy(data);
    let arti =
        parse2::parse_netdoc_multiple_sophisticated::<ArtiMicrodesc>(&ParseInput::new(&text, ""))
            .expect("no bug");
    let ours: Vec<_> = microdescs(&text).collect();
    if ours
        .iter()
        .any(|document| matches!(document.parsed, Err(ParseError::TooLarge)))
    {
        return;
    }
    assert_eq!(ours.len(), arti.len(), "document counts differ");
    let mut start = 0;
    for (ours, (arti, arti_start, arti_end)) in ours.into_iter().zip(arti) {
        assert_eq!((start, start + ours.text.len()), (arti_start, arti_end));
        start += ours.text.len();
        assert_eq!(Microdesc::parse(ours.text).is_ok(), ours.parsed.is_ok());
        match (ours.parsed, arti) {
            (Ok(ours), Ok(arti)) => compare(&ours, &arti),
            (Err(_), Err(_)) => {}
            (Err(error), Ok(_)) if ruled_divergence(&error) => {}
            (ours, arti) => panic!("verdicts differ: ours {ours:?}, Arti {:?}", arti.err()),
        }
    }
});

fn compare(ours: &Microdesc<'_>, arti: &ArtiMicrodesc) {
    assert_eq!(
        ours.has_tap_onion_key,
        arti.onion_key != MicrodescIntroItem::default()
    );
    assert_eq!(&ours.ntor_onion_key, arti.ntor_onion_key.0.as_bytes());
    assert_eq!(&ours.ed25519_id, arti.ed25519_id.pk.0.as_bytes());
    let arti_ids: &Vec<HappyFamilyId> = arti.family_ids.as_ref();
    assert_eq!(ours.family_ids.len(), arti_ids.len());
    for (ours, arti) in ours.family_ids.iter().zip(arti_ids) {
        match (ours, arti) {
            (FamilyId::Ed25519(ours), HappyFamilyId::Ed25519(arti)) => {
                assert_eq!(ours, arti.as_bytes());
            }
            (FamilyId::Unrecognized(ours), HappyFamilyId::Unrecognized(arti)) => {
                assert_eq!(ours, arti);
            }
            (ours, arti) => panic!("family ids differ: {ours:?} {arti:?}"),
        }
    }
    same_policy(&ours.ipv4_policy, &arti.ipv4_policy);
    same_policy(&ours.ipv6_policy, &arti.ipv6_policy);
}

fn same_policy(ours: &PortPolicy, arti: &ArtiPolicy) {
    assert_eq!(ours.allows(0), arti.allows_port(0));
    let shown = arti.to_string();
    let (keyword, list) = shown.split_once(' ').expect("keyword and ranges");
    let listed: Vec<(u16, u16)> = list
        .split(',')
        .map(|range| {
            let (low, high) = range.split_once('-').unwrap_or((range, range));
            (low.parse().unwrap(), high.parse().unwrap())
        })
        .collect();
    let expected = match keyword {
        "accept" => ours.allowed().to_vec(),
        _ => complement(ours.allowed()),
    };
    assert_eq!(listed, expected, "Arti shows {shown}");
}

fn complement(allowed: &[(u16, u16)]) -> Vec<(u16, u16)> {
    let mut gaps = Vec::new();
    let mut next = 1_u32;
    for &(low, high) in allowed {
        if u32::from(low) > next {
            gaps.push((u16::try_from(next).unwrap(), low - 1));
        }
        next = next.max(u32::from(high) + 1);
    }
    if next <= 65_535 {
        gaps.push((u16::try_from(next).unwrap(), u16::MAX));
    }
    gaps
}
