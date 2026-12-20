use std::net::{IpAddr, Ipv4Addr};

use anon_rpc_tor::cell::{self, CIRC_ID_LEN};
use anon_rpc_tor::circuit::{create2_cell, parse_created2};
use anon_rpc_tor::relay::{self, HANDSHAKE_NTOR_V3, LinkSpecifier};
use bytes::BytesMut;
use tor_bytes::Reader;
use tor_cell::chancell::codec::ChannelCodec;
use tor_cell::chancell::msg::{self as chanmsg, AnyChanMsg, HandshakeType};
use tor_cell::chancell::{AnyChanCell, ChanCell, CircId};
use tor_cell::relaycell::msg::{self as relaymsg, Body};
use tor_linkspec::LinkSpec;
use tor_llcrypto::pk::ed25519::Ed25519Identity;
use tor_llcrypto::pk::rsa::RsaIdentity;

use crate::meter::{Meter, keep};

const ONIONSKIN_LEN: usize = 132;
const REPLY_LEN: usize = 96;
const CIRC_ID: u32 = 0x8000_0001;
const ADDRESS: [u8; 4] = [192, 0, 2, 7];
const PORT: u16 = 9001;
const RSA_ID: [u8; 20] = [0x11; 20];
const ED_ID: [u8; 32] = [0x22; 32];

pub fn run(meter: &Meter) {
    create2(meter);
    created2(meter);
    extend2(meter);
    extended2(meter);
}

fn create2(meter: &Meter) {
    let onionskin = [0x5au8; ONIONSKIN_LEN];
    let mut ours: Vec<u8> = Vec::new();
    let mut arti = BytesMut::new();
    let mut codec = ChannelCodec::new(5);
    meter.compare(
        "CREATE2 ntor3 cell encode",
        1,
        &mut [
            ("ours", &mut || {
                ours.clear();
                create2_cell(CIRC_ID, HANDSHAKE_NTOR_V3, keep(&onionskin), &mut ours)
                    .expect("fits");
                keep(&ours);
            }),
            ("arti", &mut || {
                arti.clear();
                let message =
                    chanmsg::Create2::new(HandshakeType::NTOR_V3, keep(&onionskin).to_vec());
                let cell: AnyChanCell = ChanCell::new(CircId::new(CIRC_ID), message.into());
                codec.write_cell(cell, &mut arti).expect("fits");
                keep(&arti);
            }),
        ],
    );
}

fn created2(meter: &Meter) {
    let mut wire = Vec::new();
    let mut body = vec![0u8; 2];
    body[..2].copy_from_slice(&u16::try_from(REPLY_LEN).expect("short").to_be_bytes());
    body.extend_from_slice(&[0x6bu8; REPLY_LEN]);
    cell::encode_fixed(CIRC_ID, cell::Command::Created2, &body, &mut wire);
    let mut arti = BytesMut::new();
    let mut codec = ChannelCodec::new(5);
    meter.compare(
        "CREATED2 cell decode",
        1,
        &mut [
            ("ours", &mut || {
                let (raw, _) = cell::decode(keep(&wire), CIRC_ID_LEN)
                    .expect("valid")
                    .expect("whole");
                keep(parse_created2(raw.body).expect("valid"));
            }),
            ("arti", &mut || {
                arti.extend_from_slice(keep(&wire));
                let cell = codec
                    .decode_cell::<AnyChanMsg>(&mut arti)
                    .expect("valid")
                    .expect("whole");
                let (_, message) = cell.0.into_circid_and_msg();
                let AnyChanMsg::Created2(created) = message else {
                    panic!("a CREATED2 cell");
                };
                keep(created.into_body());
            }),
        ],
    );
}

fn ours_specifiers() -> [LinkSpecifier; 3] {
    [
        LinkSpecifier::Ipv4(keep(ADDRESS), keep(PORT)),
        LinkSpecifier::RsaId(keep(RSA_ID)),
        LinkSpecifier::Ed25519Id(keep(ED_ID)),
    ]
}

fn arti_specifiers() -> Vec<tor_linkspec::EncodedLinkSpec> {
    [
        LinkSpec::OrPort(IpAddr::V4(Ipv4Addr::from(keep(ADDRESS))), keep(PORT)),
        LinkSpec::RsaId(RsaIdentity::from(keep(RSA_ID))),
        LinkSpec::Ed25519Id(Ed25519Identity::from(keep(ED_ID))),
    ]
    .iter()
    .map(|spec| spec.encode().expect("fits"))
    .collect()
}

fn extend2(meter: &Meter) {
    let onionskin = [0x5au8; ONIONSKIN_LEN];
    meter.compare(
        "EXTEND2 ntor3 body encode, 3 specifiers",
        1,
        &mut [
            ("ours", &mut || {
                let specifiers = ours_specifiers();
                keep(
                    relay::extend2(&specifiers, HANDSHAKE_NTOR_V3, keep(&onionskin)).expect("fits"),
                );
            }),
            ("arti", &mut || {
                let message = relaymsg::Extend2::new(
                    arti_specifiers(),
                    HandshakeType::NTOR_V3,
                    keep(&onionskin).to_vec(),
                );
                let mut out = Vec::new();
                message.encode_onto(&mut out).expect("fits");
                keep(out);
            }),
        ],
    );
}

fn extended2(meter: &Meter) {
    let mut body = u16::try_from(REPLY_LEN)
        .expect("short")
        .to_be_bytes()
        .to_vec();
    body.extend_from_slice(&[0x6bu8; REPLY_LEN]);
    meter.compare(
        "EXTENDED2 body decode",
        1,
        &mut [
            ("ours", &mut || {
                keep(relay::parse_extended2(keep(&body)).expect("valid"));
            }),
            ("arti", &mut || {
                let mut reader = Reader::from_slice(keep(&body));
                keep(relaymsg::Extended2::decode_from_reader(&mut reader).expect("valid"));
            }),
        ],
    );
}
