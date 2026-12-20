#![no_main]

use libfuzzer_sys::fuzz_target;
use tls_client_fuzz::link12::{Counts, check};

fuzz_target!(|data: &[u8]| {
    check(data, &mut Counts::default());
});
