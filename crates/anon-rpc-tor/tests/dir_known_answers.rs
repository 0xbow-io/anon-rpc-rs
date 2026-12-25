use std::collections::BTreeSet;

use anon_rpc_tor::dir::{
    AuthCert, Consensus, MD_DIGEST_LEN, Microdesc, ParseError, VerifiedAuthCert, VerifyError,
    authcerts, microdesc_digest, microdescs,
};

const WINDOW_MAX: u64 = 1 << 23;
const DAY_S: u64 = 86_400;
const AUTHORITIES: usize = 9;
const SIGNATURES_NEEDED: u8 = 5;

struct Fixture {
    name: &'static str,
    consensus_zst: &'static [u8],
    certs_zst: &'static [u8],
    microdescs_zst: &'static [u8],
    lens: [usize; 3],
    valid_after_s: u64,
    relays: usize,
    signatures: usize,
    certs: (usize, usize),
    first_four_trusted: u8,
}

macro_rules! fixture {
    ($name:literal, $lens:expr, $valid_after_s:expr, $relays:expr, $signatures:expr, $certs:expr, $first_four_trusted:expr) => {
        Fixture {
            name: $name,
            consensus_zst: include_bytes!(concat!(
                "../fixtures/",
                $name,
                "/consensus-microdesc.zst"
            )),
            certs_zst: include_bytes!(concat!("../fixtures/", $name, "/authority-certs.zst")),
            microdescs_zst: include_bytes!(concat!("../fixtures/", $name, "/microdescs.zst")),
            lens: $lens,
            valid_after_s: $valid_after_s,
            relays: $relays,
            signatures: $signatures,
            certs: $certs,
            first_four_trusted: $first_four_trusted,
        }
    };
}

const FIXTURES: [Fixture; 4] = [
    fixture!(
        "dir-2026-12-19",
        [3_594_933, 28_525, 4_795_243],
        1_797_710_400,
        9_970,
        9,
        (10, 2),
        4
    ),
    fixture!(
        "dir-2026-09-15",
        [3_357_862, 17_864, 36_916_248],
        1_789_473_600,
        9_374,
        8,
        (7, 1),
        3
    ),
    fixture!(
        "dir-2026-03-15",
        [3_422_498, 17_864, 38_709_767],
        1_773_576_000,
        9_573,
        8,
        (7, 1),
        3
    ),
    fixture!(
        "dir-2025-09-15",
        [3_286_793, 20_442, 37_466_473],
        1_757_937_600,
        9_108,
        9,
        (8, 1),
        3
    ),
];

impl Fixture {
    fn consensus(&self) -> String {
        inflate(self.consensus_zst, self.lens[0])
    }

    fn certs(&self) -> String {
        inflate(self.certs_zst, self.lens[1])
    }

    fn microdescs(&self) -> String {
        inflate(self.microdescs_zst, self.lens[2])
    }
}

fn inflate(frame: &[u8], len: usize) -> String {
    let (text, rest) = zstd_decoder::decode(frame, len, WINDOW_MAX).expect("fixture decodes");
    assert_eq!(rest, &[] as &[u8]);
    assert_eq!(text.len(), len);
    String::from_utf8(text).expect("fixture is UTF-8")
}

fn verified_certs<'t>(fixture: &Fixture, text: &'t str) -> Vec<VerifiedAuthCert<'t>> {
    let mut verified = Vec::new();
    let mut untrusted = 0;
    for document in authcerts(text) {
        let cert = document.parsed.expect("every fixture certificate parses");
        assert_eq!(AuthCert::parse(document.text).as_ref(), Ok(&cert));
        match cert.verify(fixture.valid_after_s) {
            Ok(cert) => verified.push(cert),
            Err(VerifyError::UntrustedAuthority) => untrusted += 1,
            Err(error) => panic!("{}: certificate refused: {error:?}", fixture.name),
        }
    }
    assert_eq!(
        (verified.len(), untrusted),
        fixture.certs,
        "{}",
        fixture.name
    );
    verified
}

#[test]
fn real_consensus_verifies_within_its_lifetime_only() {
    for fixture in &FIXTURES {
        verifies_within_lifetime(fixture);
    }
}

fn verifies_within_lifetime(fixture: &Fixture) {
    let name = fixture.name;
    let consensus_text = fixture.consensus();
    let certs_text = fixture.certs();
    let certs = verified_certs(fixture, &certs_text);
    let valid_after_s = fixture.valid_after_s;
    let consensus = Consensus::parse(&consensus_text).expect("fixture consensus parses");
    assert_eq!(
        consensus.valid_after_s,
        i64::try_from(valid_after_s).unwrap(),
        "{name}"
    );
    assert_eq!(consensus.relays.len(), fixture.relays, "{name}");
    assert_eq!(consensus.authorities.len(), AUTHORITIES, "{name}");
    assert_eq!(consensus.signatures.len(), fixture.signatures, "{name}");
    assert_eq!(consensus.verify(&certs, valid_after_s), Ok(()), "{name}");

    let start_s = valid_after_s - u64::from(consensus.dist_delay_s) - DAY_S;
    let end_s = u64::try_from(consensus.valid_until_s).unwrap() + 3 * DAY_S;
    assert_eq!(consensus.verify(&certs, start_s), Ok(()), "{name}");
    assert_eq!(
        consensus.verify(&certs, start_s - 1),
        Err(VerifyError::NotYetValid),
        "{name}"
    );
    assert_eq!(consensus.verify(&certs, end_s), Ok(()), "{name}");
    assert_eq!(
        consensus.verify(&certs, end_s + 1),
        Err(VerifyError::Expired),
        "{name}"
    );
}

#[test]
fn changed_byte_breaks_every_signature() {
    for fixture in &FIXTURES {
        let consensus_text = fixture.consensus();
        let certs_text = fixture.certs();
        let certs = verified_certs(fixture, &certs_text);
        let at = consensus_text.find("\nw Bandwidth=").expect("a w line") + "\nw Bandwidth=".len();
        let mut changed = consensus_text.into_bytes();
        changed[at] = if changed[at] == b'1' { b'2' } else { b'1' };
        let changed = String::from_utf8(changed).unwrap();
        let consensus = Consensus::parse(&changed).expect("changed consensus still parses");
        assert_eq!(
            consensus.verify(&certs, fixture.valid_after_s),
            Err(VerifyError::InsufficientSignatures {
                valid: 0,
                needed: SIGNATURES_NEEDED
            }),
            "{}",
            fixture.name
        );
    }
}

#[test]
fn four_signatures_are_too_few() {
    for fixture in &FIXTURES {
        let consensus_text = fixture.consensus();
        let certs_text = fixture.certs();
        let certs = verified_certs(fixture, &certs_text);
        let first = consensus_text.find("\ndirectory-signature ").unwrap() + 1;
        let (body, signatures) = consensus_text.split_at(first);
        let kept: Vec<&str> = signatures
            .split_inclusive("-----END SIGNATURE-----\n")
            .take(4)
            .collect();
        let truncated = format!("{body}{}", kept.concat());
        let consensus = Consensus::parse(&truncated).expect("truncated consensus parses");
        assert_eq!(consensus.signatures.len(), 4);
        assert_eq!(
            consensus.verify(&certs, fixture.valid_after_s),
            Err(VerifyError::InsufficientSignatures {
                valid: fixture.first_four_trusted,
                needed: SIGNATURES_NEEDED
            }),
            "{}",
            fixture.name
        );
    }
}

#[test]
fn line_before_the_first_signature_is_signed() {
    for fixture in &FIXTURES {
        let consensus_text = fixture.consensus();
        let certs_text = fixture.certs();
        let certs = verified_certs(fixture, &certs_text);
        let first = consensus_text.find("\ndirectory-signature ").unwrap() + 1;
        for line in [
            "r added\n",
            "dir-source added\n",
            "directory-footer\n",
            "added\n",
        ] {
            let mut changed = consensus_text.clone();
            changed.insert_str(first, line);
            let Ok(consensus) = Consensus::parse(&changed) else {
                continue;
            };
            assert_eq!(
                consensus.verify(&certs, fixture.valid_after_s),
                Err(VerifyError::InsufficientSignatures {
                    valid: 0,
                    needed: SIGNATURES_NEEDED
                }),
                "{} {line:?}",
                fixture.name
            );
        }
    }
}

#[test]
fn every_microdescriptor_matches_a_consensus_digest() {
    for fixture in &FIXTURES {
        microdescriptors_match(fixture);
    }
}

fn microdescriptors_match(fixture: &Fixture) {
    let name = fixture.name;
    let consensus_text = fixture.consensus();
    let microdescs_text = fixture.microdescs();
    let consensus = Consensus::parse(&consensus_text).expect("fixture consensus parses");
    let wanted: BTreeSet<[u8; MD_DIGEST_LEN]> = consensus
        .relays
        .iter()
        .map(|relay| relay.md_digest)
        .collect();
    let mut found = BTreeSet::new();
    for document in microdescs(&microdescs_text) {
        let parsed: Result<Microdesc<'_>, ParseError> = document.parsed;
        if let Err(error) = parsed {
            panic!("{name}: a fixture microdescriptor is refused: {error:?}");
        }
        let digest = microdesc_digest(document.text);
        assert!(
            wanted.contains(&digest),
            "{name}: unrequested microdescriptor"
        );
        assert!(found.insert(digest), "{name}: repeated microdescriptor");
    }
    assert_eq!(found, wanted, "{name}");
}

#[test]
fn even_rsa_modulus_is_refused() {
    let microdescs_text = FIXTURES[0].microdescs();
    let first = microdescs(&microdescs_text)
        .next()
        .expect("fixture has a microdescriptor")
        .text;
    assert!(Microdesc::parse(first).is_ok());
    let odd_tail = "LjCvAgMBAAE=";
    assert!(first.contains(odd_tail));
    let even = first.replace(odd_tail, "LjCuAgMBAAE=");
    assert_eq!(
        Microdesc::parse(&even),
        Err(ParseError::ObjectData("onion-key"))
    );
}
