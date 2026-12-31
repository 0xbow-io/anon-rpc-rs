#![no_main]

use anon_rpc_nym::gateway::{Greeted, Identity};
use anon_rpc_nym::rng::Drbg;
use libfuzzer_sys::fuzz_target;

const GREETING: &str = r#"{"type":"supportedProtocol","version":7}"#;

fuzz_target!(|input: &[u8]| {
    let Ok(text) = core::str::from_utf8(input) else {
        return;
    };
    let mut rng = Drbg::new(&[7; 32]);
    let identity = Identity::new(&mut rng);
    let _ = Greeted::new([9; 32]).read(text, &identity, &mut rng);
    let greeted = Greeted::new([9; 32]).read(GREETING, &identity, &mut rng);
    let (offered, _) = greeted.expect("a gateway of a supported version");
    assert!(
        offered.read(text, &identity, &mut rng).is_err(),
        "an unsigned answer proved the gateway"
    );
});
