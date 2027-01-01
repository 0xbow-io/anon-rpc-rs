#![no_main]

use aead_ciphers_fuzz::siv::{Counts, check};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check(data, &mut Counts::default());
});
