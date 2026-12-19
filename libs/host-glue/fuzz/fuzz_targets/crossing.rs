#![no_main]

use host_glue_fuzz::{Counts, check};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check(data, &mut Counts::default());
});
