use std::hint::black_box;
use std::num::NonZero;

use anon_rpc_tor::relay;
use tor_cell::relaycell::msg::{Begin, BeginAddr, BeginHostname, Body as _};

const ROUNDS: usize = 2_000;
const FLAGS: u32 = 1;

fn arti(host: &str, port: u16) -> Vec<u8> {
    let addr = match host.parse() {
        Ok(ip) => BeginAddr::Ip(ip),
        Err(_) => BeginAddr::Hostname(BeginHostname::new(host).expect("a BEGIN hostname")),
    };
    let mut body = Vec::new();
    Begin::new(addr.encode(), NonZero::new(port).expect("a port"), FLAGS)
        .encode_onto(&mut body)
        .expect("a BEGIN body encodes");
    body
}

fn main() {
    let arm = std::env::args()
        .nth(1)
        .expect("an arm: none, raw, ours or arti");
    let hosts: Vec<(&str, u16)> = anon_rpc_tor::sim::addressed_targets()
        .map(|target| (target.host, target.port))
        .collect();
    let mut bytes = 0_usize;
    for _ in 0..ROUNDS {
        for &(host, port) in &hosts {
            let (host, port) = (black_box(host), black_box(port));
            bytes += match arm.as_str() {
                "none" => host.len() + usize::from(port & 1),
                "raw" => black_box(relay::begin(host.as_bytes(), port, FLAGS)).len(),
                "ours" => black_box(relay::begin_target(host, port, FLAGS)).len(),
                "arti" => black_box(arti(host, port)).len(),
                other => panic!("no arm {other}"),
            };
        }
    }
    println!("{arm}: {} calls, {bytes} bytes", ROUNDS * hosts.len());
}
