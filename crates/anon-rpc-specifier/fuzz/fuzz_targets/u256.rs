#![no_main]

use anon_rpc_specifier_fuzz::{Counts, check_u256};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_u256(data, &mut Counts::default());
});
