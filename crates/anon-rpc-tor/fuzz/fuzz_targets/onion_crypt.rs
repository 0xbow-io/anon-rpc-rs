#![no_main]

use anon_rpc_tor::crypt::{Body, ClientCrypt, TOR1_MATERIAL_LEN, Tor1Layer};
use anon_rpc_tor::onion::crypt::{HsLayer, MATERIAL_LEN};
use libfuzzer_sys::fuzz_target;
use tor_cell::chancell::ChanCmd;
use tor_llcrypto::cipher::aes::{Aes128Ctr, Aes256Ctr};
use tor_llcrypto::d::{Sha1, Sha3_256};
use tor_proto::bench_utils::tor1::{CryptStatePair, RelayInbound, RelayOutbound};
use tor_proto::bench_utils::{
    CryptInit, InboundRelayLayer, OutboundRelayLayer, RelayCellBody, RelayLayer,
};

const HOPS: usize = 3;
const OPS_MAX: usize = 64;

struct Relay {
    outbound: RelayOutbound<Aes128Ctr, Sha1>,
    inbound: RelayInbound<Aes128Ctr, Sha1>,
}

struct Service {
    outbound: RelayOutbound<Aes256Ctr, Sha3_256>,
    inbound: RelayInbound<Aes256Ctr, Sha3_256>,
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
        let (outbound, inbound, _) = CryptStatePair::<Aes128Ctr, Sha1>::initialize(&material)
            .expect("92 bytes")
            .split_relay_layer();
        relays.push(Relay { outbound, inbound });
    }
    let mut material = [0u8; MATERIAL_LEN];
    stream.squeeze(&mut material);
    let (mut virtual_hop, binding) = HsLayer::new(&material);
    assert_eq!(binding[..], material[MATERIAL_LEN - 20..]);
    let (service_outbound, service_inbound, _) =
        CryptStatePair::<Aes256Ctr, Sha3_256>::initialize(&material)
            .expect("148 bytes")
            .split_relay_layer();
    let mut service = Service {
        outbound: service_outbound,
        inbound: service_inbound,
    };
    for &op in ops.iter().take(OPS_MAX) {
        let mut body = [0u8; 509];
        stream.squeeze(&mut body);
        if op & 1 == 0 {
            outbound(
                &mut ours,
                &mut virtual_hop,
                &mut relays,
                &mut service,
                &body,
            );
        } else {
            inbound(
                &mut ours,
                &mut virtual_hop,
                &mut relays,
                &mut service,
                &body,
            );
        }
    }
});

fn outbound(
    ours: &mut ClientCrypt,
    virtual_hop: &mut HsLayer,
    relays: &mut [Relay],
    service: &mut Service,
    plain: &Body,
) {
    let mut body = *plain;
    let tag = virtual_hop.originate(&mut body);
    ours.encrypt_through(&mut body);
    let mut cell = cell_of(&body);
    for relay in relays.iter_mut() {
        assert!(
            relay
                .outbound
                .decrypt_outbound(ChanCmd::RELAY, &mut cell)
                .is_none()
        );
    }
    let seen = service
        .outbound
        .decrypt_outbound(ChanCmd::RELAY, &mut cell)
        .expect("the service recognizes the cell");
    assert_eq!(seen.as_ref(), &tag[..]);
    let delivered = body_of(&cell);
    assert_eq!(delivered[11..], plain[11..]);
    assert_eq!(delivered[0], plain[0]);
}

fn inbound(
    ours: &mut ClientCrypt,
    virtual_hop: &mut HsLayer,
    relays: &mut [Relay],
    service: &mut Service,
    plain: &Body,
) {
    let mut cell = cell_of(plain);
    let tag = service.inbound.originate(ChanCmd::RELAY, &mut cell);
    for relay in relays.iter_mut().rev() {
        relay.inbound.encrypt_inbound(ChanCmd::RELAY, &mut cell);
    }
    let mut body = body_of(&cell);
    assert!(ours.decrypt(&mut body).is_none());
    let seen = virtual_hop
        .decrypt(&mut body)
        .expect("the client recognizes the cell");
    assert_eq!(&seen[..], tag.as_ref());
    assert_eq!(body[11..], plain[11..]);
}
