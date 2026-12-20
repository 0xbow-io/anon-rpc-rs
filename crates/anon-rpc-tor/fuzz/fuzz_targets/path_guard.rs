#![no_main]

#[path = "path_bytes.rs"]
#[expect(
    dead_code,
    reason = "this target compares managers and shares no draw stream"
)]
mod bytes;
#[path = "path_guard_run.rs"]
mod guard_run;
#[path = "path_net.rs"]
mod net;

use anon_rpc_tor::path::relay::Flags;
use anon_rpc_tor::path::select::Directory;
use bytes::Bytes;
use libfuzzer_sys::fuzz_target;
use net::Net;
use tor_rtcompat::ToplevelBlockOn as _;

const VALID_AFTER_S: u64 = 1_700_000_000;
const START_S: u64 = VALID_AFTER_S + 600;

fuzz_target!(|data: &[u8]| {
    let mut b = Bytes(data);
    let mut net = Net::pick(&mut b, VALID_AFTER_S);
    for spec in &mut net.specs {
        if spec.rsa[1] % 2 == 1 {
            spec.flags &= !Flags::GUARD;
        }
    }
    let primary = 1 + i32::from(b.u8() % 4);
    let fixed = [
        "guard-min-filtered-sample-size",
        "guard-max-sample-size",
        "guard-n-primary-guards",
    ];
    net.params.retain(|(key, _)| !fixed.contains(key));
    net.params.extend([
        ("guard-min-filtered-sample-size", 20),
        ("guard-max-sample-size", 60),
        ("guard-n-primary-guards", primary),
        ("guard-n-primary-guards-to-use", 1),
        ("guard-n-primary-dir-guards-to-use", 1),
    ]);
    let Some(netdir) = net.arti() else {
        return;
    };
    let relays = net.relays();
    let dir = Directory::new(&relays, &net.weights, &net.params, net.valid_after_s)
        .expect("the harness builds distinct identities");
    let rt = guard_run::runtime(START_S);
    rt.clone().block_on(guard_run::run(
        rt,
        START_S,
        &netdir,
        &dir,
        b.0.to_vec(),
        true,
    ));
});
