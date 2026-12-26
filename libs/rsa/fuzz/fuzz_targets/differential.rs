#![no_main]

use libfuzzer_sys::fuzz_target;
use rsa_verify_fuzz::{Counts, Input, check};

fuzz_target!(|data: &[u8]| {
    check(&Input::read(data), &mut Counts::default());
});
