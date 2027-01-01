#![no_main]

use anon_rpc_nym::exit::{BadExit, Incoming, packets, parse};
use libfuzzer_sys::fuzz_target;

const STREAM: u64 = 7;

fn check(message: &[u8]) {
    match parse(message, STREAM) {
        Ok(Incoming::Packets(bundle)) => {
            let held: usize = packets(bundle).map(|packet| packet.len() + 2).sum();
            assert!(held <= bundle.len(), "the packets outgrow their bundle");
        }
        Ok(Incoming::Connected { addresses, .. }) => {
            assert!(
                (1_280..=1_500).contains(&addresses.mtu),
                "the MTU is out of range"
            );
        }
        Ok(Incoming::PolicyRefused(target)) => assert!(target.len() < message.len()),
        Ok(_) | Err(BadExit::Malformed | BadExit::Version(_)) => {}
        Err(BadExit::Stranger) => {
            let ours = message.get(..2) == Some(&[3, 0])
                && message.get(2..10) == Some(&STREAM.to_be_bytes());
            assert!(
                !ours || message.get(10) != Some(&1),
                "a frame of our stream is a stranger's"
            );
        }
    }
}

fuzz_target!(|input: &[u8]| {
    check(input);
    let mut framed = vec![3, 0];
    framed.extend_from_slice(&STREAM.to_be_bytes());
    framed.extend_from_slice(&[1, 0, 0, 0, 0, 0]);
    framed.extend_from_slice(input);
    check(&framed);
});
