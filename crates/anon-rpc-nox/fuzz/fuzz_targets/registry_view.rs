#![no_main]

use anon_rpc_nox::abi::{decode_profile, encode_profile};
use anon_rpc_nox::directory::parse_view;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let [members, rest @ ..] = data else {
        return;
    };
    let _ = parse_view(rest, usize::from(*members % 16));
    if let Ok(profile) = decode_profile(rest) {
        let again = encode_profile(&profile);
        assert_eq!(decode_profile(&again), Ok(profile));
    }
});
