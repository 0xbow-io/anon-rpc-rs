use std::time::{Duration, UNIX_EPOCH};

use anon_rpc_tor::dir::{Consensus, authcerts};
use anon_rpc_tor::rng::Drbg;
use anon_rpc_tor_sim::Draw;
use anon_rpc_tor_sim::client::{self, AUTHORITIES};
use anon_rpc_tor_sim::dirauth::{self, Authority, ConsensusPlan};
use anon_rpc_tor_sim::onion::Behavior as OnionBehavior;
use anon_rpc_tor_sim::world::NOW_S;
use tor_checkable::Timebound;
use tor_hscrypto::Subcredential;
use tor_hscrypto::pk::HsBlindId;
use tor_linkspec::decode::Strictness;
use tor_linkspec::{HasRelayIds as _, OwnedChanTargetBuilder};
use tor_llcrypto::pk::rsa::RsaIdentity;
use tor_netdoc::doc::authcert::{AuthCert, AuthCertUnverified};
use tor_netdoc::doc::hsdesc::{HsDesc, HsDescError};
use tor_netdoc::doc::netstatus::md::NetworkStatusUnverified;
use tor_netdoc::parse2::{self, ParseInput};

const PRE_TOLERANCE: Duration = Duration::from_hours(24);
const POST_TOLERANCE: Duration = Duration::from_hours(72);
const OFFSETS_S: [i64; 6] = [0, -43_200, -172_800, 86_400, 172_800, 345_600];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Judgement {
    Parse,
    Signature,
    Lifetime,
    Accepted,
}

struct Case {
    consensus: String,
    certs: String,
    now_s: u64,
}

fn case(seed: u64, authorities: &[Authority], world: &client::World) -> Case {
    let mut bytes = [0u8; anon_rpc_tor::rng::SEED_LEN];
    bytes[..8].copy_from_slice(&seed.to_be_bytes());
    let mut rng = Drbg::new(&bytes);
    let signers: Vec<usize> = (0..AUTHORITIES).filter(|_| rng.draw(3) != 0).collect();
    let plan = ConsensusPlan {
        valid_after_s: NOW_S - NOW_S % 3_600,
        congestion_control: true,
        shared_random: None,
        future_protocols: false,
        desc_len_max: None,
    };
    let mut consensus = dirauth::consensus(plan, authorities, &signers, &world.descs);
    if rng.draw(4) == 0 {
        consensus = consensus.replacen("Bandwidth=", "Bandwidth=9", 1);
    }
    let published_s = if rng.draw(6) == 0 {
        NOW_S - 2 * dirauth::CERT_LIFETIME_S
    } else {
        NOW_S - 86_400
    };
    let certs = authorities
        .iter()
        .map(|authority| authority.cert(published_s))
        .collect();
    let offset_s = OFFSETS_S[usize::try_from(rng.draw(6)).expect("small")];
    Case {
        consensus,
        certs,
        now_s: NOW_S.saturating_add_signed(offset_s),
    }
}

fn ours(case: &Case, trusted: &[[u8; 20]]) -> Judgement {
    let certs: Vec<_> = authcerts(&case.certs)
        .filter_map(|document| document.parsed.ok()?.verify_by(case.now_s, trusted).ok())
        .collect();
    let Ok(consensus) = Consensus::parse(&case.consensus) else {
        return Judgement::Parse;
    };
    if consensus.verify_signatures_by(&certs, trusted).is_err() {
        return Judgement::Signature;
    }
    if consensus.check_lifetime(case.now_s).is_err() {
        return Judgement::Lifetime;
    }
    Judgement::Accepted
}

fn theirs(case: &Case, trusted: &[RsaIdentity]) -> Judgement {
    let now = UNIX_EPOCH + Duration::from_secs(case.now_s);
    let certs: Vec<AuthCert> = parse2::parse_netdoc_multiple_sophisticated::<AuthCertUnverified>(
        &ParseInput::new(&case.certs, ""),
    )
    .expect("certificates lex")
    .into_iter()
    .filter_map(|(cert, _, _)| {
        cert.ok()?
            .verify(trusted)
            .ok()?
            .extend_end_bound(POST_TOLERANCE)
            .extend_start_bound(PRE_TOLERANCE)
            .if_valid_at(&now)
            .ok()
    })
    .collect();
    let Ok(unverified) =
        parse2::parse_netdoc::<NetworkStatusUnverified>(&ParseInput::new(&case.consensus, ""))
    else {
        return Judgement::Parse;
    };
    let Ok(verified) = unverified.verify(trusted, &certs) else {
        return Judgement::Signature;
    };
    let timely = verified
        .extend_end_bound(POST_TOLERANCE)
        .extend_start_bound(PRE_TOLERANCE)
        .if_valid_at(&now);
    if timely.is_err() {
        return Judgement::Lifetime;
    }
    Judgement::Accepted
}

#[test]
fn consensus_judgements_match_arti() {
    let world = client::world(0, &client::plan(0));
    let authorities = &world.authorities;
    let trusted: Vec<[u8; 20]> = authorities.iter().map(Authority::v3ident).collect();
    let trusted_arti: Vec<RsaIdentity> = trusted.iter().copied().map(RsaIdentity::from).collect();
    let count: u64 = std::env::var("SIM_COUNT").map_or(64, |v| v.parse().expect("SIM_COUNT"));
    let mut seen = std::collections::BTreeMap::new();
    for seed in 0..count {
        let case = case(seed, authorities, &world);
        let ours = ours(&case, &trusted);
        assert_eq!(ours, theirs(&case, &trusted_arti), "seed {seed}");
        *seen.entry(format!("{ours:?}")).or_insert(0u32) += 1;
    }
    println!("{count} cases: {seen:?}");
    assert!(
        seen.len() >= 3,
        "the cases reach too few judgements: {seen:?}"
    );
}

const FIXTURE_WINDOW_MAX: u64 = 1 << 23;
const DAY_S: i64 = 86_400;
const REAL_OFFSETS_S: [i64; 10] = [
    0,
    7_200,
    -DAY_S,
    -DAY_S - 300,
    -DAY_S - 301,
    -DAY_S - 1,
    10_800 + 3 * DAY_S,
    10_800 + 3 * DAY_S + 1,
    -30 * DAY_S,
    30 * DAY_S,
];
const MUTATIONS: usize = 5;

struct RealFixture {
    name: &'static str,
    consensus_zst: &'static [u8],
    certs_zst: &'static [u8],
    lens: [usize; 2],
    valid_after_s: u64,
}

macro_rules! real_fixture {
    ($name:literal, $lens:expr, $valid_after_s:expr) => {
        RealFixture {
            name: $name,
            consensus_zst: include_bytes!(concat!(
                "../../../anon-rpc-tor/fixtures/",
                $name,
                "/consensus-microdesc.zst"
            )),
            certs_zst: include_bytes!(concat!(
                "../../../anon-rpc-tor/fixtures/",
                $name,
                "/authority-certs.zst"
            )),
            lens: $lens,
            valid_after_s: $valid_after_s,
        }
    };
}

const REAL_FIXTURES: [RealFixture; 4] = [
    real_fixture!("dir-2026-12-19", [3_594_933, 28_525], 1_797_710_400),
    real_fixture!("dir-2026-09-15", [3_357_862, 17_864], 1_789_473_600),
    real_fixture!("dir-2026-03-15", [3_422_498, 17_864], 1_773_576_000),
    real_fixture!("dir-2025-09-15", [3_286_793, 20_442], 1_757_937_600),
];

fn inflate(frame: &[u8], len: usize) -> String {
    let (text, _) = zstd_decoder::decode(frame, len, FIXTURE_WINDOW_MAX).expect("fixture decodes");
    String::from_utf8(text).expect("fixture is UTF-8")
}

fn mutated(consensus: &str, certs: &str, mutation: usize) -> (String, String) {
    match mutation {
        0 => (consensus.to_owned(), certs.to_owned()),
        1 => (
            consensus.replacen("\nw Bandwidth=", "\nw Bandwidth=9", 1),
            certs.to_owned(),
        ),
        2 => {
            let first = consensus.find("\ndirectory-signature ").expect("signed") + 1;
            let (body, signatures) = consensus.split_at(first);
            let kept: String = signatures
                .split_inclusive("-----END SIGNATURE-----\n")
                .take(4)
                .collect();
            (format!("{body}{kept}"), certs.to_owned())
        }
        3 => (consensus.to_owned(), String::new()),
        _ => (
            consensus.replacen("\nvalid-after ", "\nvalid-after x", 1),
            certs.to_owned(),
        ),
    }
}

#[test]
fn real_consensus_judgements_match_arti() {
    let trusted: Vec<[u8; 20]> = anon_rpc_tor::dir::AUTHORITIES
        .iter()
        .map(|authority| authority.v3ident)
        .collect();
    let trusted_arti: Vec<RsaIdentity> = trusted.iter().copied().map(RsaIdentity::from).collect();
    let mut seen = std::collections::BTreeMap::new();
    for fixture in &REAL_FIXTURES {
        let consensus = inflate(fixture.consensus_zst, fixture.lens[0]);
        let certs = inflate(fixture.certs_zst, fixture.lens[1]);
        for mutation in 0..MUTATIONS {
            let (consensus, certs) = mutated(&consensus, &certs, mutation);
            for offset_s in REAL_OFFSETS_S {
                let case = Case {
                    consensus: consensus.clone(),
                    certs: certs.clone(),
                    now_s: fixture.valid_after_s.saturating_add_signed(offset_s),
                };
                let ours = ours(&case, &trusted);
                let name = fixture.name;
                assert_eq!(
                    ours,
                    theirs(&case, &trusted_arti),
                    "{name}: mutation {mutation}, offset {offset_s} s"
                );
                *seen.entry(format!("{ours:?}")).or_insert(0u32) += 1;
            }
        }
    }
    println!("real fixtures: {seen:?}");
    assert_eq!(seen.len(), 4, "the cases reach every judgement: {seen:?}");
}

const ONION_SEEDS: u64 = 64;

fn arti_descriptor(service: &anon_rpc_tor_sim::onion::Service) -> Result<HsDesc, HsDescError> {
    let blinded = HsBlindId::from(service.blinded);
    let subcredential = Subcredential::from(service.subcredential);
    let parsed =
        HsDesc::parse_decrypt_validate(&service.descriptor, &blinded, &subcredential, None)?;
    Ok(parsed
        .if_valid_at(&(UNIX_EPOCH + Duration::from_secs(NOW_S)))
        .expect("the service signs descriptors valid now"))
}

fn check_intro_points(seed: u64, world: &client::World, desc: &HsDesc) {
    let service = world.net.onion.as_ref().expect("the plan has a service");
    assert_eq!(
        desc.intro_points().len(),
        service.intros.len(),
        "seed {seed}"
    );
    for (point, keys) in desc.intro_points().iter().zip(&service.intros) {
        let relay = &world.net.relays[keys.relay];
        let target = OwnedChanTargetBuilder::from_encoded_linkspecs(
            Strictness::Standard,
            point.link_specifiers(),
        )
        .expect("the link specifiers decode")
        .build()
        .expect("the link specifiers name a relay");
        let ed = target.ed_identity().expect("an ed25519 identity");
        let rsa = target.rsa_identity().expect("an RSA identity");
        assert_eq!(ed.as_bytes(), &relay.identity.ed_id(), "seed {seed}");
        assert_eq!(rsa.as_bytes(), &relay.identity.rsa_id(), "seed {seed}");
        assert!(
            relay
                .identity
                .ntor_secret_for(point.ipt_ntor_key().as_bytes())
                .is_some(),
            "seed {seed}"
        );
        assert_eq!(
            point.ipt_sid_key().as_bytes(),
            keys.auth.public_key(),
            "seed {seed}"
        );
        assert_eq!(
            point.svc_ntor_key().as_bytes(),
            &keys.enc_public,
            "seed {seed}"
        );
    }
}

#[test]
fn onion_descriptors_decode_in_arti() {
    let mut honest = 0u32;
    let mut refused = 0u32;
    for seed in 0..ONION_SEEDS {
        let plan = client::plan(seed);
        let Some(behavior) = plan.onion else {
            continue;
        };
        let world = client::world(seed, &plan);
        let service = world.net.onion.as_ref().expect("the plan has a service");
        let decoded = arti_descriptor(service);
        if behavior == OnionBehavior::BadSignature {
            assert!(
                matches!(decoded, Err(HsDescError::OuterValidation(_))),
                "seed {seed}: Arti accepted a descriptor with a bad signature"
            );
            refused += 1;
            continue;
        }
        let desc = decoded.unwrap_or_else(|error| panic!("seed {seed}: {error}"));
        check_intro_points(seed, &world, &desc);
        honest += 1;
    }
    assert!(
        honest > 0 && refused > 0,
        "{honest} decoded, {refused} refused"
    );
}
