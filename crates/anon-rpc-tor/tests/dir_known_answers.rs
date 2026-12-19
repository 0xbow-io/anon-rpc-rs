use std::collections::BTreeSet;

use anon_rpc_tor::dir::{
    AuthCert, Consensus, MD_DIGEST_LEN, Microdesc, ParseError, VerifiedAuthCert, VerifyError,
    authcerts, microdesc_digest, microdescs,
};

const CONSENSUS_ZST: &[u8] = include_bytes!("../fixtures/dir-2026-12-19/consensus-microdesc.zst");
const CERTS_ZST: &[u8] = include_bytes!("../fixtures/dir-2026-12-19/authority-certs.zst");
const MICRODESCS_ZST: &[u8] = include_bytes!("../fixtures/dir-2026-12-19/microdescs.zst");
const CONSENSUS_LEN: usize = 3_594_933;
const CERTS_LEN: usize = 28_525;
const MICRODESCS_LEN: usize = 4_795_243;
const WINDOW_MAX: u64 = 1 << 23;
const VALID_AFTER_S: u64 = 1_797_710_400;
const DAY_S: u64 = 86_400;
const RELAYS: usize = 9_970;
const TRUSTED_CERTS: usize = 10;

fn inflate(frame: &[u8], len: usize) -> String {
    let (text, rest) = zstd_decoder::decode(frame, len, WINDOW_MAX).expect("fixture decodes");
    assert_eq!(rest, &[] as &[u8]);
    assert_eq!(text.len(), len);
    String::from_utf8(text).expect("fixture is UTF-8")
}

fn verified_certs(text: &str, now_s: u64) -> Vec<VerifiedAuthCert<'_>> {
    let mut verified = Vec::new();
    let mut untrusted = 0;
    for document in authcerts(text) {
        let cert = document.parsed.expect("every fixture certificate parses");
        assert_eq!(AuthCert::parse(document.text).as_ref(), Ok(&cert));
        match cert.verify(now_s) {
            Ok(cert) => verified.push(cert),
            Err(VerifyError::UntrustedAuthority) => untrusted += 1,
            Err(error) => panic!("certificate refused: {error:?}"),
        }
    }
    assert_eq!((verified.len(), untrusted), (TRUSTED_CERTS, 2));
    verified
}

#[test]
fn real_consensus_verifies_within_its_lifetime_only() {
    let consensus_text = inflate(CONSENSUS_ZST, CONSENSUS_LEN);
    let certs_text = inflate(CERTS_ZST, CERTS_LEN);
    let certs = verified_certs(&certs_text, VALID_AFTER_S);
    let consensus = Consensus::parse(&consensus_text).expect("fixture consensus parses");
    assert_eq!(
        consensus.valid_after_s,
        i64::try_from(VALID_AFTER_S).unwrap()
    );
    assert_eq!(consensus.relays.len(), RELAYS);
    assert_eq!(consensus.authorities.len(), 9);
    assert_eq!(consensus.signatures.len(), 9);
    assert_eq!(consensus.verify(&certs, VALID_AFTER_S), Ok(()));

    let start_s = VALID_AFTER_S - u64::from(consensus.dist_delay_s) - DAY_S;
    let end_s = u64::try_from(consensus.valid_until_s).unwrap() + 3 * DAY_S;
    assert_eq!(consensus.verify(&certs, start_s), Ok(()));
    assert_eq!(
        consensus.verify(&certs, start_s - 1),
        Err(VerifyError::NotYetValid)
    );
    assert_eq!(consensus.verify(&certs, end_s), Ok(()));
    assert_eq!(
        consensus.verify(&certs, end_s + 1),
        Err(VerifyError::Expired)
    );
}

#[test]
fn changed_byte_breaks_every_signature() {
    let consensus_text = inflate(CONSENSUS_ZST, CONSENSUS_LEN);
    let certs_text = inflate(CERTS_ZST, CERTS_LEN);
    let certs = verified_certs(&certs_text, VALID_AFTER_S);
    let at = consensus_text.find("\nw Bandwidth=").expect("a w line") + "\nw Bandwidth=".len();
    let mut changed = consensus_text.into_bytes();
    changed[at] = if changed[at] == b'1' { b'2' } else { b'1' };
    let changed = String::from_utf8(changed).unwrap();
    let consensus = Consensus::parse(&changed).expect("changed consensus still parses");
    assert_eq!(
        consensus.verify(&certs, VALID_AFTER_S),
        Err(VerifyError::InsufficientSignatures {
            valid: 0,
            needed: 5
        })
    );
}

#[test]
fn four_signatures_are_too_few() {
    let consensus_text = inflate(CONSENSUS_ZST, CONSENSUS_LEN);
    let certs_text = inflate(CERTS_ZST, CERTS_LEN);
    let certs = verified_certs(&certs_text, VALID_AFTER_S);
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
        consensus.verify(&certs, VALID_AFTER_S),
        Err(VerifyError::InsufficientSignatures {
            valid: 4,
            needed: 5
        })
    );
}

#[test]
fn every_microdescriptor_matches_a_consensus_digest() {
    let consensus_text = inflate(CONSENSUS_ZST, CONSENSUS_LEN);
    let microdescs_text = inflate(MICRODESCS_ZST, MICRODESCS_LEN);
    let consensus = Consensus::parse(&consensus_text).expect("fixture consensus parses");
    let wanted: BTreeSet<[u8; MD_DIGEST_LEN]> = consensus
        .relays
        .iter()
        .map(|relay| relay.md_digest)
        .collect();
    let mut found = BTreeSet::new();
    for document in microdescs(&microdescs_text) {
        let parsed: Result<Microdesc<'_>, ParseError> = document.parsed;
        parsed.expect("every fixture microdescriptor parses");
        let digest = microdesc_digest(document.text);
        assert!(wanted.contains(&digest), "unrequested microdescriptor");
        assert!(found.insert(digest), "repeated microdescriptor");
    }
    assert_eq!(found, wanted);
}

#[test]
fn even_rsa_modulus_is_refused() {
    let microdescs_text = inflate(MICRODESCS_ZST, MICRODESCS_LEN);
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
