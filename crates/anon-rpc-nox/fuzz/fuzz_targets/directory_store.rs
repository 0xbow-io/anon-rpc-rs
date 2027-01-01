#![no_main]

use anon_rpc_nox::directory::Directory;
use anon_rpc_nox::sphinx::DIFFICULTY_MAX;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let Some(directory) = Directory::decode(data) else {
        return;
    };
    assert!(directory.pow_difficulty <= DIFFICULTY_MAX);
    let mut again = Vec::new();
    directory.encode(&mut again);
    assert_eq!(&again[..], data);
});
