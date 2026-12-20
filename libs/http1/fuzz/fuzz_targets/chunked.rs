#![no_main]

use http1_fuzz::{Counts, check_chunked};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_chunked(data, &mut Counts::default());
});
