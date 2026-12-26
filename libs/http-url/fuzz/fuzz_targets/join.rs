#![no_main]

use http_url_fuzz::{Counts, check_join};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_join(data, &mut Counts::default());
});
