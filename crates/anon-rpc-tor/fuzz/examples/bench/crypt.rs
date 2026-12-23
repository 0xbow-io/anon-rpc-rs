use anon_rpc_tor::cgo::{CGO_MATERIAL_LEN, CgoLayer};
use anon_rpc_tor::crypt::{Body, ClientCrypt, TOR1_MATERIAL_LEN, Tor1Layer};
use anon_rpc_tor::onion::crypt::{HsLayer, MATERIAL_LEN};
use cipher::{KeyIvInit, StreamCipher};
use digest::Digest;
use tor_cell::chancell::ChanCmd;
use tor_llcrypto::cipher::aes::{Aes128Ctr, Aes256Ctr};
use tor_llcrypto::d::{Sha1, Sha3_256};
use tor_proto::bench_utils::tor1::CryptStatePair;
use tor_proto::bench_utils::{
    CryptInit, InboundClientCrypt, InboundRelayLayer, OutboundClientCrypt, RelayCellBody,
    RelayLayer, cgo,
};

use crate::meter::{Meter, keep};

type Pair = CryptStatePair<Aes128Ctr, Sha1>;
type HsPair = CryptStatePair<Aes256Ctr, Sha3_256>;
type CgoPair = cgo::CryptStatePair<aes::Aes128, aes::Aes128Enc>;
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
                    keep(ours.encrypt(hop, 3, keep(&mut body)).expect("hop"));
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
    for hops in [1, 3] {
        cgo_rows(meter, hops);
    }
    onion(meter);
    primitives(meter);
}

fn cgo_materials(hops: usize) -> Vec<[u8; CGO_MATERIAL_LEN]> {
    let mut xof = keccak_kmac::Shake256::new();
    xof.update(b"bench crypt cgo");
    let mut xof = xof.finalize();
    (0..hops)
        .map(|_| {
            let mut material = [0u8; CGO_MATERIAL_LEN];
            xof.squeeze(&mut material);
            material
        })
        .collect()
}

fn ours_cgo(materials: &[[u8; CGO_MATERIAL_LEN]]) -> ClientCrypt {
    let mut crypt = ClientCrypt::new();
    for material in materials {
        crypt.push_cgo(CgoLayer::new(material).0).expect("fits");
    }
    crypt
}

fn arti_cgo_out(materials: &[[u8; CGO_MATERIAL_LEN]]) -> OutboundClientCrypt {
    let mut crypt = OutboundClientCrypt::new();
    for material in materials {
        crypt.add_layer_from_pair(CgoPair::initialize(material).expect("180 bytes"));
    }
    crypt
}

fn arti_cgo_in(materials: &[[u8; CGO_MATERIAL_LEN]]) -> InboundClientCrypt {
    let mut crypt = InboundClientCrypt::new();
    for material in materials {
        crypt.add_layer_from_pair(CgoPair::initialize(material).expect("180 bytes"));
    }
    crypt
}

fn cgo_cells(materials: &[[u8; CGO_MATERIAL_LEN]], hop: usize) -> Vec<Body> {
    let mut relays: Vec<_> = materials
        .iter()
        .map(|m| {
            CgoPair::initialize(m)
                .expect("180 bytes")
                .split_relay_layer()
                .1
        })
        .collect();
    (0..CELLS)
        .map(|i| {
            let mut plain = [0u8; 509];
            plain[16] = 2;
            plain[18] = 200;
            plain[19..].fill(i.to_le_bytes()[0]);
            let mut cell = RelayCellBody::from(Box::new(plain));
            relays[hop].originate(ChanCmd::RELAY, &mut cell);
            for relay in relays[..hop].iter_mut().rev() {
                relay.encrypt_inbound(ChanCmd::RELAY, &mut cell);
            }
            cell.as_ref().try_into().expect("509 bytes")
        })
        .collect()
}

fn cgo_rows(meter: &Meter, hops: usize) {
    let materials = cgo_materials(hops);
    let hop = hops - 1;
    let mut ours = ours_cgo(&materials);
    let mut arti = arti_cgo_out(&materials);
    let mut body: Body = [7; 509];
    let mut cell = RelayCellBody::from(Box::new([7u8; 509]));
    meter.compare(
        &format!("cgo encrypt {hops}/{hops} hops"),
        1,
        &mut [
            ("ours", &mut || {
                keep(ours.encrypt(hop, 3, keep(&mut body)).expect("hop"));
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
    let cells = cgo_cells(&materials, hop);
    let mut work = cells.clone();
    let mut boxed: Vec<RelayCellBody> = cells
        .iter()
        .map(|c| RelayCellBody::from(Box::new(*c)))
        .collect();
    meter.compare(
        &format!("cgo decrypt from {hops}/{hops}"),
        CELLS as u64,
        &mut [
            ("ours", &mut || {
                work.copy_from_slice(&cells);
                let mut crypt = ours_cgo(&materials);
                for body in &mut work {
                    assert_eq!(keep(crypt.decrypt(3, body)).expect("recognized").0, hop);
                }
            }),
            ("arti", &mut || {
                for (cell, plain) in boxed.iter_mut().zip(&cells) {
                    cell.as_mut().copy_from_slice(plain);
                }
                let mut crypt = arti_cgo_in(&materials);
                for cell in &mut boxed {
                    keep(crypt.decrypt(ChanCmd::RELAY, cell).expect("recognized"));
                }
            }),
        ],
    );
    meter.compare(
        &format!("cgo state {hops} hops, both ways"),
        1,
        &mut [
            ("ours", &mut || {
                keep(ours_cgo(&materials));
            }),
            ("arti", &mut || {
                keep((arti_cgo_out(&materials), arti_cgo_in(&materials)));
            }),
        ],
    );
}

fn hs_material() -> [u8; MATERIAL_LEN] {
    let mut xof = keccak_kmac::Shake256::new();
    xof.update(b"bench crypt virtual hop");
    let mut material = [0u8; MATERIAL_LEN];
    xof.finalize().squeeze(&mut material);
    material
}

fn ours_onion(materials: &[[u8; TOR1_MATERIAL_LEN]], hs: &[u8; MATERIAL_LEN]) -> ClientCrypt {
    let mut crypt = ours_crypt(materials);
    crypt.push_virtual(HsLayer::new(hs).0).expect("fits");
    crypt
}

fn arti_onion(
    materials: &[[u8; TOR1_MATERIAL_LEN]],
    hs: &[u8; MATERIAL_LEN],
) -> (OutboundClientCrypt, InboundClientCrypt) {
    let mut out = arti_out(materials);
    let mut inb = arti_in(materials);
    out.add_layer_from_pair(HsPair::initialize(hs).expect("148 bytes"));
    inb.add_layer_from_pair(HsPair::initialize(hs).expect("148 bytes"));
    (out, inb)
}

fn onion_cells(materials: &[[u8; TOR1_MATERIAL_LEN]], hs: &[u8; MATERIAL_LEN]) -> Vec<Body> {
    let mut relays: Vec<_> = materials
        .iter()
        .map(|m| Pair::initialize(m).expect("92 bytes").split_relay_layer().1)
        .collect();
    let mut service = HsPair::initialize(hs)
        .expect("148 bytes")
        .split_relay_layer()
        .1;
    (0..CELLS)
        .map(|i| {
            let mut plain = [0u8; 509];
            plain[0] = 2;
            plain[10] = 200;
            plain[11..].fill(i.to_le_bytes()[0]);
            let mut cell = RelayCellBody::from(Box::new(plain));
            service.originate(ChanCmd::RELAY, &mut cell);
            for relay in relays.iter_mut().rev() {
                relay.encrypt_inbound(ChanCmd::RELAY, &mut cell);
            }
            cell.as_ref().try_into().expect("509 bytes")
        })
        .collect()
}

fn onion(meter: &Meter) {
    let materials = materials(3);
    let hs = hs_material();
    let mut ours = ours_onion(&materials, &hs);
    let (mut arti, _) = arti_onion(&materials, &hs);
    let mut body: Body = [7; 509];
    let mut cell = RelayCellBody::from(Box::new([7u8; 509]));
    meter.compare(
        "crypt encrypt virtual hop 4/4",
        1,
        &mut [
            ("ours", &mut || {
                keep(ours.encrypt(3, 3, keep(&mut body)).expect("hop"));
            }),
            ("arti", &mut || {
                keep(
                    arti.encrypt(ChanCmd::RELAY, keep(&mut cell), 3.into())
                        .expect("hop"),
                );
            }),
        ],
    );
    let cells = onion_cells(&materials, &hs);
    let mut work = cells.clone();
    let mut boxed: Vec<RelayCellBody> = cells
        .iter()
        .map(|c| RelayCellBody::from(Box::new(*c)))
        .collect();
    meter.compare(
        "crypt decrypt from virtual hop 4/4",
        CELLS as u64,
        &mut [
            ("ours", &mut || {
                work.copy_from_slice(&cells);
                let mut crypt = ours_onion(&materials, &hs);
                for body in &mut work {
                    assert_eq!(keep(crypt.decrypt(3, body)).expect("recognized").0, 3);
                }
            }),
            ("arti", &mut || {
                for (cell, plain) in boxed.iter_mut().zip(&cells) {
                    cell.as_mut().copy_from_slice(plain);
                }
                let (_, mut crypt) = arti_onion(&materials, &hs);
                for cell in &mut boxed {
                    keep(crypt.decrypt(ChanCmd::RELAY, cell).expect("recognized"));
                }
            }),
        ],
    );
    meter.compare(
        "crypt state 3 hops + virtual, both ways",
        1,
        &mut [
            ("ours", &mut || {
                keep(ours_onion(&materials, &hs));
            }),
            ("arti", &mut || {
                keep(arti_onion(&materials, &hs));
            }),
        ],
    );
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
                    assert_eq!(keep(crypt.decrypt(3, body)).expect("recognized").0, hop);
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

fn cgo_primitives(meter: &Meter) {
    use cipher::{BlockCipherDecrypt, KeyInit, StreamCipher as _};
    use polyval::universal_hash::UniversalHash;
    let payload = [9u8; 493];
    let tag = [4u8; 16];
    let ours = aes_gcm::polyval::Polyval::new(&[3; 16]);
    let theirs = polyval::Polyval::new(&[3u8; 16].into());
    meter.compare(
        "cgo polyval tweak 493 B",
        1,
        &mut [
            ("ours", &mut || {
                let mut blocks = [[0u8; 16]; 32];
                let flat = blocks.as_flattened_mut();
                flat[..16].copy_from_slice(keep(&tag));
                flat[16] = 1;
                flat[17..510].copy_from_slice(&payload);
                keep(ours.hash(&blocks));
            }),
            ("arti", &mut || {
                let mut hash = theirs.clone();
                let mut second = [1u8; 16];
                second[1..].copy_from_slice(&payload[..15]);
                hash.update(&[(*keep(&tag)).into(), second.into()]);
                hash.update_padded(&payload[15..]);
                keep(hash.finalize());
            }),
        ],
    );
    let ours_dec = aes_gcm::block::Aes128Dec::new(&[3; 16]);
    let theirs_dec = aes::Aes128::new(&[3u8; 16].into());
    let mut block = [5u8; 16];
    let mut other = [5u8; 16].into();
    meter.compare(
        "cgo aes128 decrypt block",
        1,
        &mut [
            ("ours", &mut || ours_dec.decrypt(keep(&mut block))),
            ("arti", &mut || theirs_dec.decrypt_block(keep(&mut other))),
        ],
    );
    let mut ours_ctr = aes_gcm::ctr::Aes128Ctr::new(&[3; 16], &[0; 16]);
    let theirs_key = aes::Aes128Enc::new(&[3u8; 16].into());
    let mut out = payload;
    let mut theirs_out = payload;
    meter.compare(
        "cgo aes128-ctr restart 493 B",
        1,
        &mut [
            ("ours", &mut || {
                ours_ctr.restart(keep(&[6; 16]));
                ours_ctr.apply(keep(&mut out));
            }),
            ("arti", &mut || {
                use cipher::InnerIvInit as _;
                let mut stream: ctr::Ctr128BE<aes::Aes128Enc> =
                    cipher::StreamCipherCoreWrapper::from_core(ctr::CtrCore::inner_iv_init(
                        theirs_key.clone(),
                        keep(&[6u8; 16]).into(),
                    ));
                stream.apply_keystream(keep(&mut theirs_out));
            }),
        ],
    );
}

fn primitives(meter: &Meter) {
    cgo_primitives(meter);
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
