#![no_main]

use http1_fuzz::{Counts, check_gunzip};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_gunzip(data, &mut Counts::default());
});
