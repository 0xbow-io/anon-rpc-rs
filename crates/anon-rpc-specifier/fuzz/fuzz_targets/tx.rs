#![no_main]

use anon_rpc_specifier_fuzz::{Counts, check_tx};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_tx(data, &mut Counts::default());
});
