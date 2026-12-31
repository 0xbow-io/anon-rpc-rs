#![no_main]
#![expect(
    clippy::disallowed_types,
    reason = "the oracle packet is built once per fuzzing process"
)]

use std::sync::OnceLock;

use anon_rpc_nox::sphinx::node::{peel, Peeled};
use anon_rpc_nox::sphinx::HEADER_LEN;
use nox_crypto::sphinx::{
    build_multi_hop_packet_with_rng, into_result, PathHop, ProcessResult, SphinxHeader,
};
use rand::rngs::StdRng;
use rand::SeedableRng;
use x25519_dalek::{PublicKey, StaticSecret};

const SECRETS: [[u8; 32]; 3] = [[7; 32], [9; 32], [11; 32]];

fn packet() -> &'static Vec<u8> {
    static PACKET: OnceLock<Vec<u8>> = OnceLock::new();
    PACKET.get_or_init(|| {
        let route: Vec<PathHop> = SECRETS
            .iter()
            .enumerate()
            .map(|(at, secret)| PathHop {
                public_key: PublicKey::from(&StaticSecret::from(*secret)),
                address: format!("https://nox-{at}.example.org"),
            })
            .collect();
        let mut rng = StdRng::seed_from_u64(5);
        build_multi_hop_packet_with_rng(&route, b"fuzz payload", 1, &mut rng).unwrap()
    })
}

enum Seen {
    Refused,
    Relay(Vec<u8>, Vec<u8>, bool),
    Final(Vec<u8>, [u8; 16], bool),
}

fn upstream(secret: &[u8; 32], packet: &[u8]) -> Seen {
    let Ok((header, body)) = SphinxHeader::from_bytes(packet) else {
        return Seen::Refused;
    };
    let Ok(verified) = header.verify(&StaticSecret::from(*secret)) else {
        return Seen::Refused;
    };
    let (delivery, v2) = (verified.delivery_id(), verified.reply_v2_flag());
    match verified.process(body.to_vec()).map(into_result) {
        Ok(ProcessResult::Forward {
            next_hop,
            next_packet,
            processed_body,
        }) => Seen::Relay(
            next_hop.as_bytes().to_vec(),
            next_packet.to_bytes(&processed_body),
            v2,
        ),
        Ok(ProcessResult::Exit { payload }) => Seen::Final(payload, delivery, v2),
        Err(_) => Seen::Refused,
    }
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let [hop, at_high, at_low, rest @ ..] = data else {
        return;
    };
    let secret = &SECRETS[usize::from(*hop) % SECRETS.len()];
    let mut ours = packet().clone();
    let start = usize::from(u16::from_be_bytes([*at_high, *at_low])) % HEADER_LEN;
    for (byte, flip) in ours.iter_mut().skip(start).zip(rest) {
        *byte ^= flip;
    }
    let theirs = upstream(secret, &ours);
    match (peel(secret, &mut ours), theirs) {
        (Err(_), Seen::Refused) => {}
        (Ok(Peeled::Relay { next, v2 }), Seen::Relay(their_next, their_packet, their_v2)) => {
            assert_eq!(next, their_next);
            assert_eq!(v2, their_v2);
            assert_eq!(ours, their_packet);
        }
        (Ok(Peeled::Final { v2, delivery_id }), Seen::Final(payload, their_id, their_v2)) => {
            assert_eq!(v2, their_v2);
            assert_eq!(delivery_id, their_id);
            assert_eq!(&ours[HEADER_LEN..], &payload[..]);
        }
        (ours, _) => panic!("the peels disagree: ours {:?}", ours.map(|_| ())),
    }
});
