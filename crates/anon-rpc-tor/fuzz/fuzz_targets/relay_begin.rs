#![no_main]

use std::num::NonZero;

use anon_rpc_tor::relay;
use libfuzzer_sys::fuzz_target;
use tor_cell::relaycell::msg::{Begin, BeginAddr, BeginFlags, BeginHostname, Body};

fuzz_target!(|data: &[u8]| {
    let Some((&[port_high, port_low, f0, f1, f2, f3], host)) = data.split_first_chunk::<6>() else {
        return;
    };
    let port = u16::from_be_bytes([port_high, port_low]);
    let flags = u32::from_be_bytes([f0, f1, f2, f3]) & BeginFlags::all().bits();
    let ours = relay::begin(host, port, flags);
    let (Some(port), Ok(hostname)) = (NonZero::new(port), BeginHostname::new(host)) else {
        return;
    };
    let mut arti = Vec::new();
    Begin::new(BeginAddr::Hostname(hostname).encode_raw(), port, flags)
        .encode_onto(&mut arti)
        .expect("a BEGIN body always encodes");
    assert_eq!(ours, arti);
    let Ok(target) = std::str::from_utf8(host) else {
        return;
    };
    let addr = match target.parse() {
        Ok(ip) => BeginAddr::Ip(ip),
        Err(_) => match BeginHostname::new(target) {
            Ok(hostname) => BeginAddr::Hostname(hostname),
            Err(_) => return,
        },
    };
    let mut arti = Vec::new();
    Begin::new(addr.encode(), port, flags)
        .encode_onto(&mut arti)
        .expect("a BEGIN body always encodes");
    assert_eq!(
        relay::begin_target(target, port.get(), flags),
        arti,
        "{target:?}"
    );
});
