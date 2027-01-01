#![no_main]

use anon_rpc_nox::payload::{decode_tunnel_reply, Fin, TunnelReply};
use nox_core::models::payloads::{decode_payload, TunnelFinV1, TunnelReplyV1};

fn fin(fin: Option<TunnelFinV1>) -> Option<Fin> {
    fin.map(|fin| match fin {
        TunnelFinV1::Eof => Fin::Eof,
        TunnelFinV1::NeedSurbs => Fin::NeedSurbs,
        TunnelFinV1::Expired => Fin::Expired,
    })
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    match (
        decode_tunnel_reply(data),
        decode_payload::<TunnelReplyV1>(data),
    ) {
        (Err(_), Err(_)) => {}
        (
            Ok(TunnelReply::Data {
                seq,
                offset,
                data,
                fin: ours,
            }),
            Ok(TunnelReplyV1::Data {
                seq: s,
                offset: o,
                data: d,
                fin: f,
            }),
        ) => {
            assert_eq!((seq, offset, data, ours), (s, o, &d[..], fin(f)));
        }
        (
            Ok(TunnelReply::Rejected {
                seq,
                code,
                retryable,
                detail,
            }),
            Ok(TunnelReplyV1::Rejected {
                seq: s,
                code: c,
                retryable: r,
                detail: d,
            }),
        ) => {
            assert_eq!((seq, retryable, detail.as_str()), (s, r, d.as_str()));
            assert_eq!(code.name(), format!("{c:?}"));
        }
        (ours, theirs) => panic!(
            "the decoders disagree: ours {:?}, nox-core {:?}",
            ours.is_ok(),
            theirs.is_ok()
        ),
    }
});
