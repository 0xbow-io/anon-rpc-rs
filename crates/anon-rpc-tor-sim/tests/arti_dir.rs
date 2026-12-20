use std::time::{Duration, UNIX_EPOCH};

use anon_rpc_tor::dir::{Consensus, authcerts};
use anon_rpc_tor::rng::Drbg;
use anon_rpc_tor_sim::Draw;
use anon_rpc_tor_sim::client::{self, AUTHORITIES};
use anon_rpc_tor_sim::dirauth::{self, Authority, ConsensusPlan};
use anon_rpc_tor_sim::world::NOW_S;
use tor_checkable::Timebound;
use tor_llcrypto::pk::rsa::RsaIdentity;
use tor_netdoc::doc::authcert::{AuthCert, AuthCertUnverified};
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
