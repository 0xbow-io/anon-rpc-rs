#![no_main]

use anon_rpc_nym::gateway::{Identity, Offered};
use anon_rpc_nym::rng::Drbg;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: &[u8]| {
    let Ok(text) = core::str::from_utf8(input) else {
        return;
    };
    let mut rng = Drbg::new(&[7; 32]);
    let identity = Identity::new(&mut rng);
    let (offered, _) = Offered::new([9; 32], &identity, &mut rng);
    assert!(
        offered.read(text, &identity, &mut rng).is_err(),
        "an unsigned answer proved the gateway"
    );
});
