use anon_rpc_tor::crypt::{Body, ClientCrypt, TOR1_MATERIAL_LEN, Tor1Layer};
use cipher::{KeyIvInit, StreamCipher};
use digest::Digest;
use tor_cell::chancell::ChanCmd;
use tor_llcrypto::cipher::aes::{Aes128Ctr, Aes256Ctr};
use tor_llcrypto::d::{Sha1, Sha3_256};
use tor_proto::bench_utils::tor1::CryptStatePair;
use tor_proto::bench_utils::{
    CryptInit, InboundClientCrypt, InboundRelayLayer, OutboundClientCrypt, RelayCellBody,
    RelayLayer,
};

use crate::meter::{Meter, keep};

type Pair = CryptStatePair<Aes128Ctr, Sha1>;
const CELLS: usize = 256;

fn materials(hops: usize) -> Vec<[u8; TOR1_MATERIAL_LEN]> {
    let mut xof = keccak_kmac::Shake256::new();
    xof.update(b"bench crypt");
    let mut xof = xof.finalize();
    (0..hops)
        .map(|_| {
            let mut material = [0u8; TOR1_MATERIAL_LEN];
            xof.squeeze(&mut material);
            material
        })
        .collect()
}

fn ours_crypt(materials: &[[u8; TOR1_MATERIAL_LEN]]) -> ClientCrypt {
    let mut crypt = ClientCrypt::new();
    for material in materials {
        crypt.push(Tor1Layer::new(material).0).expect("fits");
    }
    crypt
}

fn arti_out(materials: &[[u8; TOR1_MATERIAL_LEN]]) -> OutboundClientCrypt {
    let mut crypt = OutboundClientCrypt::new();
    for material in materials {
        crypt.add_layer_from_pair(Pair::initialize(material).expect("92 bytes"));
    }
    crypt
}

fn arti_in(materials: &[[u8; TOR1_MATERIAL_LEN]]) -> InboundClientCrypt {
    let mut crypt = InboundClientCrypt::new();
    for material in materials {
        crypt.add_layer_from_pair(Pair::initialize(material).expect("92 bytes"));
    }
    crypt
}

fn inbound_cells(materials: &[[u8; TOR1_MATERIAL_LEN]], hop: usize) -> Vec<Body> {
    let mut relays: Vec<_> = materials
        .iter()
        .map(|m| Pair::initialize(m).expect("92 bytes").split_relay_layer().1)
        .collect();
    (0..CELLS)
        .map(|i| {
            let mut plain = [0u8; 509];
            plain[0] = 2;
            plain[10] = 200;
            plain[11..].fill(i.to_le_bytes()[0]);
            let mut cell = RelayCellBody::from(Box::new(plain));
            relays[hop].originate(ChanCmd::RELAY, &mut cell);
            for relay in relays[..hop].iter_mut().rev() {
                relay.encrypt_inbound(ChanCmd::RELAY, &mut cell);
            }
            cell.as_ref().try_into().expect("509 bytes")
        })
        .collect()
}

pub fn run(meter: &Meter) {
    for hops in 1..=3 {
        let materials = materials(hops);
        let hop = hops - 1;
        let mut ours = ours_crypt(&materials);
        let mut arti = arti_out(&materials);
        let mut body: Body = [7; 509];
        let mut cell = RelayCellBody::from(Box::new([7u8; 509]));
        meter.compare(
            &format!("crypt encrypt {hops}/{hops} hops"),
            1,
            &mut [
                ("ours", &mut || {
                    keep(ours.encrypt(hop, keep(&mut body)).expect("hop"));
                }),
                ("arti", &mut || {
                    keep(
                        arti.encrypt(
                            ChanCmd::RELAY,
                            keep(&mut cell),
                            u8::try_from(hop).expect("three hops").into(),
                        )
                        .expect("hop"),
                    );
                }),
            ],
        );
        decrypt(meter, &materials, hops, hop);
        state(meter, &materials, hops);
    }
    primitives(meter);
}

fn decrypt(meter: &Meter, materials: &[[u8; TOR1_MATERIAL_LEN]], hops: usize, hop: usize) {
    let cells = inbound_cells(materials, hop);
    let mut work = cells.clone();
    let mut boxed: Vec<RelayCellBody> = cells
        .iter()
        .map(|c| RelayCellBody::from(Box::new(*c)))
        .collect();
    meter.compare(
        &format!("crypt decrypt from {}/{hops}", hop + 1),
        CELLS as u64,
        &mut [
            ("ours", &mut || {
                work.copy_from_slice(&cells);
                let mut crypt = ours_crypt(materials);
                for body in &mut work {
                    assert_eq!(keep(crypt.decrypt(body)).expect("recognized").0, hop);
                }
            }),
            ("arti", &mut || {
                for (cell, plain) in boxed.iter_mut().zip(&cells) {
                    cell.as_mut().copy_from_slice(plain);
                }
                let mut crypt = arti_in(materials);
                for cell in &mut boxed {
                    keep(crypt.decrypt(ChanCmd::RELAY, cell).expect("recognized"));
                }
            }),
        ],
    );
}

fn state(meter: &Meter, materials: &[[u8; TOR1_MATERIAL_LEN]], hops: usize) {
    meter.compare(
        &format!("crypt state {hops} hops, both ways"),
        1,
        &mut [
            ("ours", &mut || {
                keep(ours_crypt(materials));
            }),
            ("arti", &mut || {
                keep((arti_out(materials), arti_in(materials)));
            }),
        ],
    );
}

fn primitives(meter: &Meter) {
    let key = [3u8; 16];
    let mut ours = aes_gcm::ctr::Aes128Ctr::new(&key, &[0; 16]);
    let mut theirs = Aes128Ctr::new(&key.into(), &[0u8; 16].into());
    let mut buffer = [5u8; 509];
    let mut other = [5u8; 509];
    meter.compare(
        "aes128-ctr 509 B",
        1,
        &mut [
            ("ours", &mut || ours.apply(keep(&mut buffer))),
            ("rustcr", &mut || theirs.apply_keystream(keep(&mut other))),
        ],
    );
    let data = [9u8; 509];
    let mut running = sha1::Sha1::new();
    running.update(b"seed");
    let mut theirs = Sha1::new();
    theirs.update(b"seed");
    meter.compare(
        "sha1 update 509 B + clone-finalize",
        1,
        &mut [
            ("ours", &mut || {
                running.update(keep(&data));
                keep(running.clone().finalize());
            }),
            ("rustcr", &mut || {
                Digest::update(&mut theirs, keep(&data));
                keep(theirs.clone().finalize());
            }),
        ],
    );
    let key = [3u8; 32];
    let mut ours = aes_gcm::ctr::Aes256Ctr::new(&key, &[0; 16]);
    let mut theirs = Aes256Ctr::new(&key.into(), &[0u8; 16].into());
    meter.compare(
        "aes256-ctr 509 B",
        1,
        &mut [
            ("ours", &mut || ours.apply(keep(&mut buffer))),
            ("rustcr", &mut || theirs.apply_keystream(keep(&mut other))),
        ],
    );
    let mut running = keccak_kmac::Sha3_256::new();
    running.update(b"seed");
    let mut theirs = Sha3_256::new();
    theirs.update(b"seed");
    meter.compare(
        "sha3-256 update 509 B + clone-finalize",
        1,
        &mut [
            ("ours", &mut || {
                running.update(keep(&data));
                keep(running.clone().finalize());
            }),
            ("rustcr", &mut || {
                Digest::update(&mut theirs, keep(&data));
                keep(theirs.clone().finalize());
            }),
        ],
    );
}
