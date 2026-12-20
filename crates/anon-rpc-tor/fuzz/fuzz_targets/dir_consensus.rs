#![no_main]

use std::fmt::Write as _;
use std::time::{Duration, UNIX_EPOCH};

use anon_rpc_tor::dir::{
    Consensus, ConsensusAuthority, DigestAlgorithm, Lifetime, RouterStatus, VerifiedAuthCert,
    Weight, authcerts,
};
use dir_common::{
    FIXTURES, FIXTURES_LEN, POST_TOLERANCE, PRE_TOLERANCE, ruled_divergence, same_protocols, secs,
    v3idents,
};
use libfuzzer_sys::fuzz_target;
use tor_checkable::Timebound;
use tor_netdoc::doc::authcert::{AuthCert, AuthCertUnverified};
use tor_netdoc::doc::netstatus::md::{NetworkStatusUnverified, RouterStatus as ArtiRouter};
use tor_netdoc::doc::netstatus::{ConsensusAuthorityEntry, RelayBandwidth, SoftwareVersion};
use tor_netdoc::parse2::{self, NetdocParseableUnverified, ParseInput};

const EDIT_LEN: usize = 5;
const EDITS_MAX: usize = 8;

fuzz_target!(|data: &[u8]| {
    let Some((&mode, rest)) = data.split_first() else {
        return;
    };
    if mode & 1 == 0 {
        parse_both(&String::from_utf8_lossy(rest));
    } else {
        mutated_real(rest);
    }
});

fn parse_both(text: &str) -> Option<(Consensus<'_>, NetworkStatusUnverified)> {
    let ours = Consensus::parse(text);
    let lifetime = Lifetime::parse(text);
    let arti = parse2::parse_netdoc::<NetworkStatusUnverified>(&ParseInput::new(text, ""));
    match (ours, arti) {
        (Ok(ours), Ok(arti)) => {
            compare(&ours, &arti);
            let full = Lifetime {
                valid_after_s: ours.valid_after_s,
                fresh_until_s: ours.fresh_until_s,
                valid_until_s: ours.valid_until_s,
            };
            assert_eq!(lifetime, Ok(full), "the header-only lifetime differs");
            Some((ours, arti))
        }
        (Err(error), Ok(_)) if ruled_divergence(&error) => None,
        (Err(_), Err(_)) => None,
        (ours, arti) => panic!("verdicts differ: ours {ours:?}, Arti {:?}", arti.err()),
    }
}

fn mutated_real(data: &[u8]) {
    let Some((delta, edits)) = data.split_first_chunk::<4>() else {
        return;
    };
    let fixture = &FIXTURES[data.len() % FIXTURES_LEN];
    let now_s = fixture
        .valid_after_s
        .saturating_add_signed(i64::from(i32::from_le_bytes(*delta)));
    let mut text = fixture.consensus().as_bytes().to_vec();
    for &[a, b, c, d, byte] in edits.as_chunks::<EDIT_LEN>().0.iter().take(EDITS_MAX) {
        let at = usize::try_from(u32::from_le_bytes([a, b, c, d])).unwrap() % text.len();
        text[at] = byte & 0x7f;
    }
    let Ok(text) = String::from_utf8(text) else {
        return;
    };
    let Some((ours, arti)) = parse_both(&text) else {
        return;
    };
    let ours_ok = ours
        .verify(&our_certs(fixture.certs(), now_s), now_s)
        .is_ok();
    let now = UNIX_EPOCH + Duration::from_secs(now_s);
    let arti_ok = arti
        .verify(v3idents(), &arti_certs(fixture.certs(), now_s))
        .is_ok_and(|bound| {
            bound
                .extend_end_bound(POST_TOLERANCE)
                .extend_start_bound(PRE_TOLERANCE)
                .check_valid_at(&now)
                .is_ok()
        });
    assert_eq!(ours_ok, arti_ok, "verification verdicts differ at {now_s}");
}

fn our_certs(certs: &'static str, now_s: u64) -> Vec<VerifiedAuthCert<'static>> {
    authcerts(certs)
        .filter_map(|document| document.parsed.ok()?.verify(now_s).ok())
        .collect()
}

fn arti_certs(certs: &str, now_s: u64) -> Vec<AuthCert> {
    let now = UNIX_EPOCH + Duration::from_secs(now_s);
    parse2::parse_netdoc_multiple_sophisticated::<AuthCertUnverified>(&ParseInput::new(certs, ""))
        .expect("no bug")
        .into_iter()
        .filter_map(|(cert, _, _)| {
            cert.ok()?
                .verify(v3idents())
                .ok()?
                .extend_end_bound(POST_TOLERANCE)
                .extend_start_bound(PRE_TOLERANCE)
                .if_valid_at(&now)
                .ok()
        })
        .collect()
}

fn compare(ours: &Consensus<'_>, arti: &NetworkStatusUnverified) {
    compare_preamble(ours, arti);
    compare_body(ours, arti);
}

fn compare_preamble(ours: &Consensus<'_>, arti: &NetworkStatusUnverified) {
    let (body, _) = arti.inspect_unverified();
    let preamble = &body.preamble;
    assert_eq!(ours.consensus_method, preamble.consensus_method.0);
    assert_eq!(ours.valid_after_s, secs(*preamble.lifetime.valid_after));
    assert_eq!(ours.fresh_until_s, secs(*preamble.lifetime.fresh_until));
    assert_eq!(ours.valid_until_s, secs(*preamble.lifetime.valid_until));
    assert_eq!(ours.vote_delay_s, preamble.voting_delay.vote_seconds);
    assert_eq!(ours.dist_delay_s, preamble.voting_delay.dist_seconds);
    let joined =
        |set: &std::collections::BTreeSet<&str>| set.iter().copied().collect::<Vec<_>>().join(",");
    assert_eq!(
        joined(&ours.client_versions),
        preamble.client_versions.to_string()
    );
    assert_eq!(
        joined(&ours.server_versions),
        preamble.server_versions.to_string()
    );
    assert_eq!(ours.known_flags, preamble.known_flags.known.as_repr());
    let statuses = &preamble.proto_statuses;
    same_protocols(
        &ours.recommended_client_protocols(),
        &statuses.client.recommended,
    );
    same_protocols(&ours.required_client_protocols(), &statuses.client.required);
    same_protocols(
        &ours.recommended_relay_protocols(),
        &statuses.relay.recommended,
    );
    same_protocols(&ours.required_relay_protocols(), &statuses.relay.required);
    let mut arti_params: Vec<(String, i32)> = preamble
        .params
        .without_defaults()
        .iter()
        .map(|(name, value)| (name.clone(), *value))
        .collect();
    arti_params.sort();
    let ours_params: Vec<(String, i32)> = ours
        .params
        .iter()
        .map(|(name, value)| (name.to_owned(), value))
        .collect();
    assert_eq!(ours_params, arti_params);
}

fn compare_body(ours: &Consensus<'_>, arti: &NetworkStatusUnverified) {
    let (body, sigs) = arti.inspect_unverified();
    let preamble = &body.preamble;
    let shared = [
        (
            &ours.shared_random_previous,
            &preamble.shared_rand.shared_rand_previous_value,
        ),
        (
            &ours.shared_random_current,
            &preamble.shared_rand.shared_rand_current_value,
        ),
    ];
    for (ours, arti) in shared {
        assert_eq!(ours.is_some(), arti.is_some());
        if let (Some(ours), Some(arti)) = (ours, arti) {
            assert_eq!(ours.reveals, arti.n_reveals);
            assert_eq!(&ours.value, AsRef::<[u8; 32]>::as_ref(&arti.value));
            assert_eq!(ours.timestamp_s, arti.timestamp.map(|time| secs(*time)));
        }
    }
    compare_authorities(&ours.authorities, &body.authority.authorities);
    assert_eq!(
        ours.superseded_authorities.len(),
        body.authority.superseded_keys.len()
    );
    assert_eq!(ours.relays.len(), body.routers.len());
    for (ours, arti) in ours.relays.iter().zip(&body.routers) {
        compare_router(ours, arti);
    }
    let mut arti_weights: Vec<(String, i32)> = body
        .footer
        .consensus
        .bandwidth_weights
        .iter()
        .map(|(name, value)| (name.clone(), *value))
        .collect();
    arti_weights.sort();
    let ours_weights: Vec<(String, i32)> = ours
        .bandwidth_weights
        .iter()
        .map(|(name, value)| (name.to_owned(), value))
        .collect();
    assert_eq!(ours_weights, arti_weights);
    let arti_sigs = &sigs.sigs.directory_signature;
    assert_eq!(ours.signatures.len(), arti_sigs.len());
    for (ours, arti) in ours.signatures.iter().zip(arti_sigs) {
        assert_eq!(&ours.identity, arti.key_ids.id_fingerprint.as_bytes());
        assert_eq!(
            &ours.signing_key_digest,
            arti.key_ids.sk_fingerprint.as_bytes()
        );
        let algorithm = arti.digest_algo.algorithm().to_string();
        match ours.algorithm {
            DigestAlgorithm::Sha1 => assert_eq!(algorithm, "sha1"),
            DigestAlgorithm::Sha256 => assert_eq!(algorithm, "sha256"),
            DigestAlgorithm::Unknown(name) => assert_eq!(algorithm, name),
        }
    }
}

fn compare_authorities(ours: &[ConsensusAuthority<'_>], arti: &[ConsensusAuthorityEntry]) {
    assert_eq!(ours.len(), arti.len());
    for (ours, arti) in ours.iter().zip(arti) {
        let source = &arti.dir_source;
        assert_eq!(ours.source.nickname, source.nickname.as_str());
        assert_eq!(&ours.source.identity, source.identity.as_bytes());
        assert_eq!(ours.source.hostname, source.hostname.to_string());
        assert_eq!(ours.source.ip, source.ip);
        assert_eq!(ours.source.dir_port, source.dir_port);
        assert_eq!(ours.source.or_port, source.or_port);
        assert_eq!(ours.contact, arti.contact.to_string());
        assert_eq!(
            ours.vote_digest.to_ascii_lowercase(),
            hex(&arti.vote_digest.0)
        );
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut out, byte| {
        write!(out, "{byte:02x}").expect("writing to a String succeeds");
        out
    })
}

fn compare_router(ours: &RouterStatus<'_>, arti: &ArtiRouter) {
    assert_eq!(ours.nickname, arti.r.nickname.as_str());
    assert_eq!(&ours.rsa_identity, arti.r.identity.as_bytes());
    assert_eq!(ours.ipv4, arti.r.ip);
    assert_eq!(ours.or_port, arti.r.or_port);
    assert_eq!(ours.dir_port, arti.r.dir_port);
    assert_eq!(ours.md_digest, arti.m.0);
    assert_eq!(ours.addresses, arti.a);
    assert_eq!(ours.flags, arti.flags.known.as_repr());
    match (&ours.version, &arti.version) {
        (None, None) => {}
        (Some(ours), Some(SoftwareVersion::Other(arti))) => assert_eq!(*ours, arti.to_string()),
        (Some(ours), Some(SoftwareVersion::CTor(_))) => assert!(ours.starts_with("Tor ")),
        (ours, arti) => panic!("versions differ: {ours:?} {arti:?}"),
    }
    same_protocols(&ours.protocols(), &arti.protos);
    match (ours.weight, arti.w.effective()) {
        (Weight::Measured(ours), RelayBandwidth::Measured(arti))
        | (Weight::Unmeasured(ours), RelayBandwidth::Unmeasured(arti)) => {
            assert_eq!(ours, arti);
        }
        (ours, arti) => panic!("weights differ: {ours:?} {arti:?}"),
    }
}
