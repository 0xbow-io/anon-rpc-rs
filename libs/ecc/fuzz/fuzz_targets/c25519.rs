#![no_main]

use ecc_p384_fuzz::c25519::{NAMES, check};
use ecc_p384_fuzz::common::Counts;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check(data, &mut Counts::new(&NAMES));
});
