#![no_main]

use anon_rpc_nox::payload::{decode_padded_relayer, Relayer, RELAYER_PADDED_MAX};
use nox_core::models::payloads::{decode_padded_relayer_payload_limited, RelayerPayload};

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let theirs = decode_padded_relayer_payload_limited(data, RELAYER_PADDED_MAX as u64);
    match (decode_padded_relayer(data, RELAYER_PADDED_MAX), theirs) {
        (
            Ok(Relayer::AnonymousRequest { inner, count, .. }),
            Ok(RelayerPayload::AnonymousRequest {
                inner: their_inner,
                reply_surbs,
            }),
        ) => {
            assert_eq!(inner, &their_inner[..]);
            assert_eq!(count, reply_surbs.len());
        }
        (Ok(Relayer::Fragment(_)), Ok(RelayerPayload::Fragment { .. })) => {}
        (Err(_), Ok(RelayerPayload::AnonymousRequest { reply_surbs, .. }))
            if reply_surbs
                .iter()
                .any(|surb| surb.id != *b"nox:surb:v2\0\0\0\0\0") => {}
        (Err(_), Ok(RelayerPayload::AnonymousRequest { .. } | RelayerPayload::Fragment { .. })) => {
            panic!("we refuse a payload nox-core reads")
        }
        (Ok(_), theirs) => panic!(
            "we read a payload nox-core reads as {:?}",
            theirs.map(|_| ())
        ),
        (Err(_), _) => {}
    }
});
