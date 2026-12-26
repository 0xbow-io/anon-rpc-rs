#![no_main]

use anon_rpc_specifier_fuzz::{Counts, check_text};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_text(data, &mut Counts::default());
});
