use std::hint::black_box;

use anon_rpc_tor::target::refusal;
use anon_rpc_tor_sim_arti::targets;
use arti_client::IntoTorAddr as _;

const ROUNDS: usize = 2_000;

fn main() {
    let arm = std::env::args().nth(1).expect("an arm: none, ours or arti");
    let hosts = targets::hosts();
    let started = std::time::Instant::now();
    let mut refused = 0_usize;
    for _ in 0..ROUNDS {
        for (host, port) in &hosts {
            let (host, port) = (black_box(host.as_str()), black_box(*port));
            refused += match arm.as_str() {
                "none" => usize::from(host.len() > usize::from(port)),
                "ours" => usize::from(refusal(host, port).is_some()),
                "arti" => usize::from((host, port).into_tor_addr().is_err_and(|_| true)),
                other => panic!("no arm {other}"),
            };
        }
    }
    let calls = ROUNDS * hosts.len();
    let elapsed = started.elapsed();
    println!(
        "{arm}: {calls} calls, {refused} counted, {:.1} ns a call",
        elapsed.as_secs_f64() * 1e9
            / f64::from(u32::try_from(calls).expect("fewer than 2^32 calls"))
    );
}
