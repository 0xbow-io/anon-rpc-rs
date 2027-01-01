#![no_main]

use anon_rpc_nym::address::{Recipient, decode_key};
use anon_rpc_nym::fragment::Reassembly;
use anon_rpc_nym::message::{Reply, parse_reply};
use anon_rpc_nym::packet::CONTENT_LEN;
use anon_rpc_nym::sphinx::open_payload;
use libfuzzer_sys::fuzz_target;

fn check_key(input: &[u8]) {
    let Ok(text) = core::str::from_utf8(input) else {
        return;
    };
    let upstream = bs58::decode(text).into_vec().ok();
    let upstream = upstream.filter(|key| key.len() == 32);
    assert_eq!(decode_key(text).ok().map(Vec::from), upstream);
}

fn check_reassembly(input: &[u8], exit: &Recipient) {
    let mut reassembly = Reassembly::default();
    for (at, step) in input.chunks(8).enumerate() {
        let mut content = [0u8; CONTENT_LEN];
        content[..step.len()].copy_from_slice(step);
        content[0] |= 0x80;
        content[1..3].fill(0);
        if let Ok(Some(message)) = reassembly.insert(&content, at as u64) {
            let len = message.len();
            if let Ok(Reply::Data(data)) = parse_reply(message, exit) {
                assert!(data.len() < len);
            }
        }
        assert!(reassembly.open_sets() <= 64, "the open sets have no bound");
    }
}

fuzz_target!(|input: &[u8]| {
    let exit = Recipient {
        identity: [1; 32],
        encryption: [2; 32],
        gateway: [3; 32],
    };
    check_key(input);
    check_reassembly(input, &exit);
    let _ = parse_reply(input.to_vec(), &exit);
    if let Ok(message) = open_payload(input) {
        assert!(message.len() + 17 <= input.len());
        assert!(input.starts_with(&[0; 16]));
    }
});
