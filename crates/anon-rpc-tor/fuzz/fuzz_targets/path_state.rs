#![no_main]

use anon_rpc_tor::path::state::{decode_cbt, decode_guards, encode_cbt, encode_guards};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let Some((&which, body)) = data.split_first() else {
        return;
    };
    if which % 2 == 0 {
        if let Ok(set) = decode_guards(body) {
            let text = encode_guards(&set);
            assert_eq!(
                text.as_bytes(),
                body,
                "an accepted guard state re-encodes to its own bytes"
            );
            assert_eq!(decode_guards(text.as_bytes()), Ok(set));
        }
    } else if let Ok(cbt) = decode_cbt(body) {
        let text = encode_cbt(&cbt);
        assert_eq!(
            text.as_bytes(),
            body,
            "an accepted timeout history re-encodes to its own bytes"
        );
        assert_eq!(decode_cbt(text.as_bytes()), Ok(cbt));
    }
});
