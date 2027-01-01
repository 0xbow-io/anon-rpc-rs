#![no_main]

use ecc_p384_fuzz::common::Counts;
use ecc_p384_fuzz::x25519_unclamped::{NAMES, check};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check(data, &mut Counts::new(&NAMES));
});
