#![no_main]

use libfuzzer_sys::fuzz_target;
use ml_dsa_verify_fuzz::{Counts, Input, check};

fuzz_target!(|data: &[u8]| {
    check(&Input::read(data), &mut Counts::default());
});
