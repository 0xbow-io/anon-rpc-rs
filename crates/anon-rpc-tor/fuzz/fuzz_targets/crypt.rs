#![no_main]

use anon_rpc_tor::crypt::{Body, ClientCrypt, TOR1_MATERIAL_LEN, Tor1Layer};
use libfuzzer_sys::fuzz_target;
use tor_cell::chancell::ChanCmd;
use tor_llcrypto::cipher::aes::Aes128Ctr;
use tor_llcrypto::d::Sha1;
use tor_proto::bench_utils::tor1::{CryptStatePair, RelayInbound, RelayOutbound};
use tor_proto::bench_utils::{
    CryptInit, InboundRelayLayer, OutboundRelayLayer, RelayCellBody, RelayLayer,
};

type Pair = CryptStatePair<Aes128Ctr, Sha1>;
const HOPS: usize = 3;
const OPS_MAX: usize = 64;

struct Relay {
    outbound: RelayOutbound<Aes128Ctr, Sha1>,
    inbound: RelayInbound<Aes128Ctr, Sha1>,
}

fn body_of(cell: &RelayCellBody) -> Body {
    cell.as_ref()
        .try_into()
        .expect("a relay cell body is 509 bytes")
}

fn cell_of(body: &Body) -> RelayCellBody {
    RelayCellBody::from(Box::new(*body))
}

fuzz_target!(|data: &[u8]| {
    let Some((seed, ops)) = data.split_first_chunk::<16>() else {
        return;
    };
    let mut stream = keccak_kmac::Shake256::new();
    stream.update(seed);
    let mut stream = stream.finalize();
    let mut ours = ClientCrypt::new();
    let mut relays = Vec::new();
    for _ in 0..HOPS {
        let mut material = [0u8; TOR1_MATERIAL_LEN];
        stream.squeeze(&mut material);
        ours.push(Tor1Layer::new(&material).0)
            .expect("three hops fit");
        let (outbound, inbound, _) = Pair::initialize(&material)
            .expect("92 bytes")
            .split_relay_layer();
        relays.push(Relay { outbound, inbound });
    }
    for &op in ops.iter().take(OPS_MAX) {
        let hop = usize::from(op >> 1) % HOPS;
        let mut body = [0u8; 509];
        stream.squeeze(&mut body);
        if op & 1 == 0 {
            outbound(&mut ours, &mut relays, hop, &body);
        } else {
            inbound(&mut ours, &mut relays, hop, &body);
        }
    }
});

fn outbound(ours: &mut ClientCrypt, relays: &mut [Relay], hop: usize, plain: &Body) {
    let mut body = *plain;
    let tag = ours.encrypt(hop, 3, &mut body).expect("the hop exists");
    let mut cell = cell_of(&body);
    for (index, relay) in relays.iter_mut().enumerate().take(hop + 1) {
        let seen = relay.outbound.decrypt_outbound(ChanCmd::RELAY, &mut cell);
        if index == hop {
            let seen = seen.expect("the target hop recognizes the cell");
            assert_eq!(seen.as_ref(), tag.as_slice());
        } else {
            assert!(seen.is_none());
        }
    }
    let delivered = body_of(&cell);
    assert_eq!(delivered[11..], plain[11..]);
    assert_eq!(delivered[0], plain[0]);
}

fn inbound(ours: &mut ClientCrypt, relays: &mut [Relay], hop: usize, plain: &Body) {
    let mut cell = cell_of(plain);
    let tag = relays[hop].inbound.originate(ChanCmd::RELAY, &mut cell);
    for relay in relays[..hop].iter_mut().rev() {
        relay.inbound.encrypt_inbound(ChanCmd::RELAY, &mut cell);
    }
    let mut body = body_of(&cell);
    let (seen_hop, seen_tag) = ours
        .decrypt(3, &mut body)
        .expect("the client recognizes the cell");
    assert_eq!(seen_hop, hop);
    assert_eq!(seen_tag.as_slice(), tag.as_ref());
    assert_eq!(body[11..], plain[11..]);
}
