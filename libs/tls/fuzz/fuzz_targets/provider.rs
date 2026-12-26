#![no_main]

use libfuzzer_sys::fuzz_target;
use tls_client_fuzz::{PrimitiveCounts, check_primitives};

fuzz_target!(|data: &[u8]| {
    check_primitives(data, &mut PrimitiveCounts::default());
});
