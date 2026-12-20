use anon_rpc_tor::cell::{self, CIRC_ID_LEN, Command};
use anon_rpc_tor::cert::{EdCert, RsaCrossCert};
use anon_rpc_tor::link::{self, AuthChallenge, Certs, Netinfo};
use bytes::BytesMut;
use tor_bytes::Reader;
use tor_cell::chancell::codec::ChannelCodec;
use tor_cell::chancell::msg::{self, AnyChanMsg};
use tor_cell::chancell::{AnyChanCell, ChanCell, CircId};
use tor_checkable::{ExternallySigned, SelfSigned, Timebound};

use crate::meter::{Meter, keep};
use crate::vectors::{Channel, certs_body};

const STREAM_CELLS: usize = 64;
const STREAM_CELLS_U32: u32 = 64;
const _: () = assert!(STREAM_CELLS == STREAM_CELLS_U32 as usize);

fn relay_stream() -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..=u8::try_from(STREAM_CELLS - 1).expect("64 cells") {
        let body = [i; 509];
        cell::encode_fixed(0x8000_0001 + u32::from(i), Command::Relay, &body, &mut out);
    }
    out
}

pub fn run(meter: &Meter, channel: &Channel) {
    codec(meter);
    handshake_messages(meter, channel);
    challenge_netinfo(meter);
    certs(meter, channel);
}

fn codec(meter: &Meter) {
    let stream = relay_stream();
    let mut ours_buf: Vec<u8> = Vec::new();
    let mut arti_buf = BytesMut::new();
    let mut codec = ChannelCodec::new(5);
    meter.compare(
        "cell decode RELAY (append + split)",
        STREAM_CELLS as u64,
        &mut [
            ("ours", &mut || {
                ours_buf.clear();
                ours_buf.extend_from_slice(&stream);
                let mut at = 0;
                while let Some((raw, used)) =
                    cell::decode(&ours_buf[at..], CIRC_ID_LEN).expect("valid")
                {
                    keep(raw.body);
                    at += used;
                }
            }),
            ("arti", &mut || {
                arti_buf.extend_from_slice(&stream);
                while let Some(cell) = codec
                    .decode_cell::<AnyChanMsg>(&mut arti_buf)
                    .expect("valid")
                {
                    keep(cell);
                }
            }),
        ],
    );
    let body = [0x42u8; 509];
    let mut ours_out: Vec<u8> = Vec::new();
    let mut arti_out = BytesMut::new();
    meter.compare(
        "cell encode RELAY",
        STREAM_CELLS as u64,
        &mut [
            ("ours", &mut || {
                ours_out.clear();
                for i in 0..STREAM_CELLS_U32 {
                    cell::encode_fixed(0x8000_0001 + i, Command::Relay, keep(&body), &mut ours_out);
                }
            }),
            ("arti", &mut || {
                arti_out.clear();
                for i in 0..STREAM_CELLS_U32 {
                    let msg = msg::Relay::from_raw(*keep(&body));
                    let cell: AnyChanCell = ChanCell::new(CircId::new(0x8000_0001 + i), msg.into());
                    codec.write_cell(cell, &mut arti_out).expect("fits");
                }
            }),
        ],
    );
}

fn handshake_messages(meter: &Meter, channel: &Channel) {
    let versions = [0u8, 3, 0, 4, 0, 5];
    meter.compare(
        "VERSIONS parse + negotiate",
        1,
        &mut [
            ("ours", &mut || {
                keep(link::negotiate(keep(&versions)).expect("shared"));
            }),
            ("arti", &mut || {
                let v = Reader::from_slice(keep(&versions))
                    .extract::<msg::Versions>()
                    .expect("ok");
                keep(v.best_shared_link_protocol(&link::LINK_VERSIONS));
            }),
        ],
    );
    let certs = certs_body(&channel.certs);
    meter.compare(
        "CERTS parse + find 4 types",
        1,
        &mut [
            ("ours", &mut || {
                let parsed = Certs::parse(keep(&certs)).expect("ok");
                for t in [2, 4, 5, 7] {
                    keep(parsed.only(t).expect("one"));
                }
            }),
            ("arti", &mut || {
                let parsed = Reader::from_slice(keep(&certs))
                    .extract::<msg::Certs>()
                    .expect("ok");
                for t in [2u8, 4, 5, 7] {
                    keep(parsed.cert_body(t.into()).expect("one"));
                }
            }),
        ],
    );
}

fn challenge_netinfo(meter: &Meter) {
    let mut challenge = vec![0x42; 32];
    challenge.extend_from_slice(&[0, 2, 0, 1, 0, 3]);
    meter.compare(
        "AUTH_CHALLENGE parse",
        1,
        &mut [
            ("ours", &mut || {
                keep(AuthChallenge::parse(keep(&challenge)).expect("ok"));
            }),
            ("arti", &mut || {
                keep(
                    Reader::from_slice(keep(&challenge))
                        .extract::<msg::AuthChallenge>()
                        .expect("ok"),
                );
            }),
        ],
    );
    let netinfo = [
        0x5f, 0x6f, 0x6c, 0xa0, 4, 4, 127, 0, 0, 1, 1, 4, 4, 192, 0, 2, 1,
    ];
    meter.compare(
        "NETINFO parse",
        1,
        &mut [
            ("ours", &mut || {
                keep(Netinfo::parse(keep(&netinfo)).expect("ok"));
            }),
            ("arti", &mut || {
                keep(
                    Reader::from_slice(keep(&netinfo))
                        .extract::<msg::Netinfo>()
                        .expect("ok"),
                );
            }),
        ],
    );
}

fn certs(meter: &Meter, channel: &Channel) {
    let identity = channel.cert(4);
    let tls = channel.cert(5);
    let cross = channel.cert(7);
    meter.compare(
        "ed25519 cert parse",
        1,
        &mut [
            ("ours", &mut || {
                keep(EdCert::parse(keep(identity)).expect("ok"));
            }),
            ("arti", &mut || {
                keep(tor_cert::Ed25519Cert::decode(keep(identity)).expect("ok"));
            }),
        ],
    );
    meter.compare(
        "ed25519 cert parse + verify (type 4)",
        1,
        &mut [
            ("ours", &mut || {
                let cert = EdCert::parse(keep(identity)).expect("ok");
                let signer = cert.signer(None).expect("included");
                cert.verify(&signer, 0).expect("valid");
            }),
            ("arti", &mut || {
                let cert = tor_cert::Ed25519Cert::decode(keep(identity))
                    .expect("ok")
                    .should_have_signing_key()
                    .expect("included")
                    .check_signature()
                    .expect("valid");
                keep(cert.dangerously_assume_timely());
            }),
        ],
    );
    meter.compare(
        "rsa cross-cert parse + digest",
        1,
        &mut [
            ("ours", &mut || {
                keep(RsaCrossCert::parse(keep(cross)).expect("ok").digest());
            }),
            ("arti", &mut || {
                let cert = tor_cert::rsa::RsaCrosscert::decode(keep(cross)).expect("ok");
                let cert = cert
                    .dangerously_assume_wellsigned()
                    .dangerously_assume_timely();
                keep(*cert.digest());
            }),
        ],
    );
    keep(tls);
}
