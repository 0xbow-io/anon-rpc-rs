#![no_main]

use anon_rpc_nox::payload::decode_service_response;
use nox_core::models::payloads::{decode_payload, RelayerPayload};

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let theirs = decode_payload::<RelayerPayload>(data);
    match (decode_service_response(data), theirs) {
        (
            Ok((request_id, fragment)),
            Ok(RelayerPayload::ServiceResponse {
                request_id: their_id,
                fragment: theirs,
            }),
        ) => {
            assert_eq!(request_id, their_id);
            assert_eq!(fragment.message_id, theirs.message_id);
            assert_eq!(fragment.total, theirs.total_fragments);
            assert_eq!(fragment.sequence, theirs.sequence);
            assert_eq!(fragment.data, &theirs.data[..]);
            let fec = fragment.fec.map(|fec| (fec.data_shards, fec.original_len));
            let their_fec = theirs
                .fec
                .map(|fec| (fec.data_shard_count, fec.original_data_len));
            assert_eq!(fec, their_fec);
        }
        (Err(_), Ok(RelayerPayload::ServiceResponse { .. })) => {
            panic!("we refuse a response nox-core reads")
        }
        (Ok(_), _) => panic!("we read a response nox-core refuses"),
        (Err(_), _) => {}
    }
});
