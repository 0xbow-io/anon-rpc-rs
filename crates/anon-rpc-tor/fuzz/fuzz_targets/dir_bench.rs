use std::time::{Duration, Instant, UNIX_EPOCH};

use anon_rpc_tor::dir::{Consensus, authcerts};
use dir_common::{
    POST_TOLERANCE, PRE_TOLERANCE, VALID_AFTER_S, real_certs, real_consensus, v3idents,
};
use tor_checkable::Timebound;
use tor_netdoc::doc::authcert::AuthCertUnverified;
use tor_netdoc::doc::netstatus::md::NetworkStatusUnverified;
use tor_netdoc::parse2::{self, ParseInput};

const ROUNDS: usize = 21;

fn ours() {
    let certs: Vec<_> = authcerts(real_certs())
        .filter_map(|document| document.parsed.ok()?.verify(VALID_AFTER_S).ok())
        .collect();
    let consensus = Consensus::parse(real_consensus()).expect("consensus parses");
    consensus
        .verify(&certs, VALID_AFTER_S)
        .expect("consensus verifies");
    assert!(consensus.relays.len() > 1000);
}

fn arti() {
    let now = UNIX_EPOCH + Duration::from_secs(VALID_AFTER_S);
    let certs: Vec<_> = parse2::parse_netdoc_multiple_sophisticated::<AuthCertUnverified>(
        &ParseInput::new(real_certs(), ""),
    )
    .expect("certificates lex")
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
    .collect();
    let consensus =
        parse2::parse_netdoc::<NetworkStatusUnverified>(&ParseInput::new(real_consensus(), ""))
            .expect("consensus parses")
            .verify(v3idents(), &certs)
            .expect("consensus verifies")
            .extend_end_bound(POST_TOLERANCE)
            .extend_start_bound(PRE_TOLERANCE)
            .if_valid_at(&now)
            .expect("consensus is timely");
    let _ = consensus;
}

#[expect(
    clippy::disallowed_methods,
    reason = "a benchmark reads the clock it reports"
)]
fn measure(name: &str, run: fn()) {
    run();
    let mut times = Vec::new();
    for _ in 0..ROUNDS {
        let start = Instant::now();
        run();
        times.push(start.elapsed());
    }
    times.sort();
    println!(
        "{name}: median {:?}, min {:?} over {ROUNDS} rounds",
        times[ROUNDS / 2],
        times[0]
    );
}

fn main() {
    let _ = (real_consensus(), real_certs(), v3idents());
    match std::env::args().nth(1).as_deref() {
        Some("ours") => measure("anon-rpc-tor", ours),
        Some("arti") => measure("tor-netdoc 0.49", arti),
        _ => println!("fixtures only"),
    }
}
