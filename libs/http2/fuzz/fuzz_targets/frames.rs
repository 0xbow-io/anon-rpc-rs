#![no_main]

use http2_fuzz::{Counts, check_frames};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_frames(data, &mut Counts::default());
});
