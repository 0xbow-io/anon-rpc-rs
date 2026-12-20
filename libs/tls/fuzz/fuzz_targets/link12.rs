#![no_main]

use libfuzzer_sys::fuzz_target;
use tls_client_fuzz::link12::{Counts, Target, check};

fuzz_target!(|data: &[u8]| {
    check(Target::Link, data, &mut Counts::default());
});
