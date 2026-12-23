#![no_main]

use anon_rpc_tor::cgo::{CGO_MATERIAL_LEN, CgoLayer};
use anon_rpc_tor::crypt::{Body, ClientCrypt, SendmeTag, TOR1_MATERIAL_LEN, Tor1Layer};
use libfuzzer_sys::fuzz_target;
use tor_cell::chancell::ChanCmd;
use tor_llcrypto::cipher::aes::Aes128Ctr;
use tor_llcrypto::d::Sha1;
use tor_proto::bench_utils::{
    CryptInit, InboundRelayLayer, OutboundRelayLayer, RelayCellBody, RelayLayer, cgo, tor1,
};

type Tor1Pair = tor1::CryptStatePair<Aes128Ctr, Sha1>;
type CgoPair = cgo::CryptStatePair<aes::Aes128, aes::Aes128Enc>;
const HOPS: usize = 3;
const OPS_MAX: usize = 64;

#[expect(
    clippy::large_enum_variant,
    reason = "three relays per input; boxing them would only add allocations to the oracle"
)]
enum Relay {
    Tor1(
        tor1::RelayOutbound<Aes128Ctr, Sha1>,
        tor1::RelayInbound<Aes128Ctr, Sha1>,
    ),
    Cgo(
        cgo::RelayOutbound<aes::Aes128, aes::Aes128Enc>,
        cgo::RelayInbound<aes::Aes128, aes::Aes128Enc>,
    ),
}

impl Relay {
    fn outbound(&mut self) -> &mut dyn OutboundRelayLayer {
        match self {
            Self::Tor1(outbound, _) => outbound,
            Self::Cgo(outbound, _) => outbound,
        }
    }

    fn inbound(&mut self) -> &mut dyn InboundRelayLayer {
        match self {
            Self::Tor1(_, inbound) => inbound,
            Self::Cgo(_, inbound) => inbound,
        }
    }

    fn header_len(&self) -> usize {
        match self {
            Self::Tor1(..) => 11,
            Self::Cgo(..) => 16,
        }
    }
}

fn body_of(cell: &RelayCellBody) -> Body {
    cell.as_ref()
        .try_into()
        .expect("a relay cell body is 509 bytes")
}

fn cell_of(body: &Body) -> RelayCellBody {
    RelayCellBody::from(Box::new(*body))
}

fn hop(stream: &mut keccak_kmac::Shake256Reader, ours: &mut ClientCrypt) -> Relay {
    let mut kind = [0u8; 1];
    stream.squeeze(&mut kind);
    if kind[0] & 1 == 0 {
        let mut material = [0u8; TOR1_MATERIAL_LEN];
        stream.squeeze(&mut material);
        ours.push(Tor1Layer::new(&material).0)
            .expect("three hops fit");
        let (outbound, inbound, _) = Tor1Pair::initialize(&material)
            .expect("92 bytes")
            .split_relay_layer();
        return Relay::Tor1(outbound, inbound);
    }
    let mut material = [0u8; CGO_MATERIAL_LEN];
    stream.squeeze(&mut material);
    ours.push_cgo(CgoLayer::new(&material).0)
        .expect("three hops fit");
    let (outbound, inbound, _) = CgoPair::initialize(&material)
        .expect("180 bytes")
        .split_relay_layer();
    Relay::Cgo(outbound, inbound)
}

fuzz_target!(|data: &[u8]| {
    let Some((seed, ops)) = data.split_first_chunk::<16>() else {
        return;
    };
    let mut stream = keccak_kmac::Shake256::new();
    stream.update(seed);
    let mut stream = stream.finalize();
    let mut ours = ClientCrypt::new();
    let mut relays: Vec<Relay> = (0..HOPS).map(|_| hop(&mut stream, &mut ours)).collect();
    for &op in ops.iter().take(OPS_MAX) {
        let hop = usize::from(op >> 2) % HOPS;
        let command = if op & 2 == 0 {
            ChanCmd::RELAY
        } else {
            ChanCmd::RELAY_EARLY
        };
        let mut body = [0u8; 509];
        stream.squeeze(&mut body);
        if op & 1 == 0 {
            outbound(&mut ours, &mut relays, hop, command, &body);
        } else {
            inbound(&mut ours, &mut relays, hop, &body);
        }
    }
});

fn outbound(
    ours: &mut ClientCrypt,
    relays: &mut [Relay],
    hop: usize,
    command: ChanCmd,
    plain: &Body,
) {
    let mut body = *plain;
    let tag = ours
        .encrypt(hop, command.into(), &mut body)
        .expect("the hop exists");
    let mut cell = cell_of(&body);
    for (index, relay) in relays.iter_mut().enumerate().take(hop + 1) {
        let seen = relay.outbound().decrypt_outbound(command, &mut cell);
        if index == hop {
            let seen = seen.expect("the target hop recognizes the cell");
            assert_eq!(seen.as_ref(), tag.as_slice());
        } else {
            assert!(seen.is_none());
        }
    }
    let delivered = body_of(&cell);
    let header = relays[hop].header_len();
    assert_eq!(delivered[header..], plain[header..]);
    if let SendmeTag::Digest(_) = tag {
        assert_eq!(delivered[0], plain[0]);
    }
}

fn inbound(ours: &mut ClientCrypt, relays: &mut [Relay], hop: usize, plain: &Body) {
    let mut cell = cell_of(plain);
    let tag = relays[hop].inbound().originate(ChanCmd::RELAY, &mut cell);
    for relay in relays[..hop].iter_mut().rev() {
        relay.inbound().encrypt_inbound(ChanCmd::RELAY, &mut cell);
    }
    let mut body = body_of(&cell);
    let (seen_hop, seen_tag) = ours
        .decrypt(ChanCmd::RELAY.into(), &mut body)
        .expect("the client recognizes the cell");
    assert_eq!(seen_hop, hop);
    assert_eq!(seen_tag.as_slice(), tag.as_ref());
    let header = relays[hop].header_len();
    assert_eq!(body[header..], plain[header..]);
}
