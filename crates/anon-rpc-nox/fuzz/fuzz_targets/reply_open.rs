#![no_main]

use anon_rpc_nox::rng::Drbg;
use anon_rpc_nox::sphinx::node::{peel, Peeled};
use anon_rpc_nox::sphinx::{Hop, HEADER_LEN};
use anon_rpc_nox::surb;

const SECRET: [u8; 32] = [3; 32];

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let [len_high, len_low, at_high, at_low, rest @ ..] = data else {
        return;
    };
    let public =
        x25519_dalek::PublicKey::from(&x25519_dalek::StaticSecret::from(SECRET)).to_bytes();
    let hops = [Hop {
        key: &public,
        address: b"https://client.example.org",
    }];
    let mut rng = Drbg::new(&[1; 64]);
    let (block, recovery) = surb::new_v2(&hops, 1, &mut rng).unwrap();
    let message = vec![0x5a; usize::from(u16::from_be_bytes([*len_high, *len_low])) % 32_000];
    let Ok(mut sealed) = block.seal(&message) else {
        return;
    };
    assert!(matches!(
        peel(&SECRET, &mut sealed),
        Ok(Peeled::Final { v2: true, .. })
    ));
    let mut body = sealed.split_off(HEADER_LEN);
    let start = usize::from(u16::from_be_bytes([*at_high, *at_low])) % body.len();
    let mut changed = false;
    for (byte, flip) in body.iter_mut().skip(start).zip(rest) {
        *byte ^= flip;
        changed |= *flip != 0;
    }
    match recovery.open(&mut body) {
        Ok(opened) => {
            assert!(!changed, "a changed reply opened");
            assert_eq!(&body[..opened], &message[..]);
        }
        Err(_) => assert!(changed, "an unchanged reply did not open"),
    }
});
