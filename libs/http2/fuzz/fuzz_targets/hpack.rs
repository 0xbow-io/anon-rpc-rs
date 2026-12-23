#![no_main]

use http2_fuzz::{Counts, check_hpack};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_hpack(data, &mut Counts::default());
});
