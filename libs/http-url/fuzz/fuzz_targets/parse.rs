#![no_main]

use http_url_fuzz::{Counts, check_parse};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_parse(data, &mut Counts::default());
});
