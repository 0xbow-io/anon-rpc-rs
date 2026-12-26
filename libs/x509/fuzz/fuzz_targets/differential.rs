#![no_main]

use libfuzzer_sys::fuzz_target;
use x509_verify_fuzz::{Counts, check};

fuzz_target!(|data: &[u8]| {
    check(data, &mut Counts::default());
});
