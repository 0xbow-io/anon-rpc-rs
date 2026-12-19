#![no_main]

use keccak_kmac_fuzz::{Counts, Input, check};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check(&Input::read(data), &mut Counts::default());
});
