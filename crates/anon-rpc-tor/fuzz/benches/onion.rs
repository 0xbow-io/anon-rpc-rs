use std::convert::Infallible;
use std::hint::black_box;
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant, UNIX_EPOCH};

use anon_rpc_tor::crypt::Body;
use anon_rpc_tor::onion::address::OnionAddress;
use anon_rpc_tor::onion::crypt::{HsLayer, MATERIAL_LEN};
use anon_rpc_tor::onion::desc::{Middle, Outer, decode};
use anon_rpc_tor::onion::hsdir::{HsDirParams, HsDirRing};
use anon_rpc_tor::onion::inner::Inner;
use anon_rpc_tor::onion::keys::{Blinded, TimePeriod, blind};
use anon_rpc_tor::onion::ntor::{HsNtorClient, ServiceKeys};
use anon_rpc_tor::onion::rend::introduce1_header;
use sha3::{Digest, Sha3_256};
use tor_cell::chancell::ChanCmd;
use tor_checkable::Timebound;
use tor_hscrypto::Subcredential;
use tor_hscrypto::pk::{HsId, HsIdKey, HsIntroPtSessionIdKey, HsSvcNtorKey, HsSvcNtorKeypair};
use tor_llcrypto::cipher::aes::Aes256Ctr;
use tor_llcrypto::d::Sha3_256 as ArtiSha3;
use tor_llcrypto::pk::{curve25519, ed25519};
use tor_netdoc::doc::hsdesc::HsDesc;
use tor_proto::bench_utils::tor1::CryptStatePair;
use tor_proto::bench_utils::{
    ClientLayer, CryptInit, InboundClientLayer, InboundRelayLayer, OutboundClientLayer,
    RelayCellBody, RelayLayer,
};
use tor_proto::client::circuit::handshake::KeyGenerator;
use tor_proto::client::circuit::handshake::hs_ntor::{
    HsNtorClientState, HsNtorServiceInfo, server_receive_intro,
};

#[path = "onion/peak.rs"]
mod peak;

use peak::{CURRENT, PEAK};

const ROUNDS: usize = 15;
const PAIRED_ROUNDS: usize = 41;
const ADDRESS: &str = "25njqamcweflpvkl73j4szahhihoc4xt3ktcgjnpaingr5yhkenl5sid.onion";
const IDENTITY: [u8; 32] = [
    0x83, 0x39, 0x90, 0xb0, 0x85, 0xc1, 0xa6, 0x88, 0xc1, 0xd4, 0xc8, 0xb1, 0xf6, 0xb5, 0x6a, 0xfa,
    0xf5, 0xa2, 0xec, 0xa6, 0x74, 0x44, 0x9e, 0x1d, 0x70, 0x4f, 0x83, 0x76, 0x5c, 0xcb, 0x7b, 0xc6,
];
const HSDESC1: &str = include_str!("../../tests/vectors/onion/hsdesc1.txt");
const HSDESC1_BLINDED: [u8; 32] = [
    0x43, 0xcc, 0x0d, 0x62, 0xfc, 0x62, 0x52, 0xf5, 0x78, 0x70, 0x5c, 0xa6, 0x45, 0xa4, 0x61, 0x09,
    0xe2, 0x65, 0x29, 0x03, 0x43, 0xb1, 0x13, 0x7e, 0x90, 0x18, 0x97, 0x44, 0xb2, 0x0b, 0x3f, 0x2d,
];
const HSDESC1_SUBCREDENTIAL: [u8; 32] = [
    0x78, 0x21, 0x0a, 0x0d, 0x2c, 0x72, 0xbb, 0x7a, 0x0c, 0xaf, 0x60, 0x6b, 0xcd, 0x93, 0x8b, 0x9a,
    0x36, 0x96, 0x89, 0x4f, 0xdd, 0xdb, 0xc3, 0xb8, 0x7d, 0x42, 0x47, 0x53, 0xa7, 0xe3, 0xdf, 0x37,
];
const HSDESC1_NOW_S: u64 = 1_674_529_200;
const RELAYS: usize = 8_000;
const CELLS: usize = 1_000;

struct Measure {
    nanos_per_op: f64,
    peak_bytes: usize,
}

#[expect(
    clippy::disallowed_methods,
    reason = "a benchmark reads the wall clock"
)]
#[expect(
    clippy::cast_precision_loss,
    reason = "nanosecond means fit an f64 well past any run here"
)]
fn measure(iterations: usize, mut op: impl FnMut()) -> Measure {
    op();
    let base = CURRENT.load(Ordering::Relaxed);
    PEAK.store(base, Ordering::Relaxed);
    op();
    let peak_bytes = PEAK.load(Ordering::Relaxed) - base;
    let mut rounds: Vec<f64> = (0..ROUNDS)
        .map(|_| {
            let start = Instant::now();
            for _ in 0..iterations {
                op();
            }
            start.elapsed().as_nanos() as f64 / iterations as f64
        })
        .collect();
    rounds.sort_by(f64::total_cmp);
    Measure {
        nanos_per_op: rounds[ROUNDS / 2],
        peak_bytes,
    }
}

fn peak(op: &mut impl FnMut()) -> usize {
    op();
    let base = CURRENT.load(Ordering::Relaxed);
    PEAK.store(base, Ordering::Relaxed);
    op();
    PEAK.load(Ordering::Relaxed) - base
}

#[expect(
    clippy::disallowed_methods,
    reason = "a benchmark reads the wall clock"
)]
#[expect(
    clippy::cast_precision_loss,
    reason = "nanosecond means fit an f64 well past any run here"
)]
fn timed(iterations: usize, op: &mut impl FnMut()) -> f64 {
    let start = Instant::now();
    for _ in 0..iterations {
        op();
    }
    start.elapsed().as_nanos() as f64 / iterations as f64
}

fn compare(
    iterations: usize,
    mut ours: impl FnMut(),
    mut arti: impl FnMut(),
) -> (Measure, Measure) {
    let peaks = (peak(&mut ours), peak(&mut arti));
    let mut rounds = (Vec::new(), Vec::new());
    for _ in 0..PAIRED_ROUNDS {
        rounds.0.push(timed(iterations, &mut ours));
        rounds.1.push(timed(iterations, &mut arti));
    }
    rounds.0.sort_by(f64::total_cmp);
    rounds.1.sort_by(f64::total_cmp);
    (
        Measure {
            nanos_per_op: rounds.0[PAIRED_ROUNDS / 2],
            peak_bytes: peaks.0,
        },
        Measure {
            nanos_per_op: rounds.1[PAIRED_ROUNDS / 2],
            peak_bytes: peaks.1,
        },
    )
}

fn report(name: &str, ours: &Measure, arti: &Measure) {
    println!(
        "{name:<22} ours {:>12.0} ns {:>8} B peak | arti {:>12.0} ns {:>8} B peak | time ratio {:.2}",
        ours.nanos_per_op,
        ours.peak_bytes,
        arti.nanos_per_op,
        arti.peak_bytes,
        ours.nanos_per_op / arti.nanos_per_op,
    );
}

struct Sponge(keccak_kmac::Shake256Reader);

impl Sponge {
    fn new(domain: &[u8]) -> Self {
        let mut hash = keccak_kmac::Shake256::new();
        hash.update(domain);
        Self(hash.finalize())
    }

    fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        self.0.squeeze(&mut out);
        out
    }
}

impl rand_core::TryRng for Sponge {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(u32::from_le_bytes(self.array()))
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(u64::from_le_bytes(self.array()))
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        self.0.squeeze(dst);
        Ok(())
    }
}

impl rand_core::TryCryptoRng for Sponge {}

fn address() {
    let ours = measure(100_000, || {
        black_box(OnionAddress::parse(black_box(ADDRESS)).expect("valid"));
    });
    let arti = measure(100_000, || {
        black_box(black_box(ADDRESS).parse::<HsId>().expect("valid"));
    });
    report("address parse", &ours, &arti);
}

fn blinding() {
    let period = TimePeriod {
        interval_num: 1234,
        length_minutes: 1440,
        offset_s: 43_200,
    };
    let ours = measure(2_000, || {
        black_box(blind(black_box(&IDENTITY), &period).expect("valid"));
    });
    let arti_period = tor_hscrypto::time::TimePeriod::new(
        Duration::from_hours(24),
        UNIX_EPOCH + Duration::from_secs(106_710_633),
        Duration::from_hours(12),
    )
    .expect("period");
    let key = HsIdKey::try_from(HsId::from(IDENTITY)).expect("valid");
    let arti = measure(2_000, || {
        black_box(
            black_box(&key)
                .compute_blinded_key(arti_period)
                .expect("valid"),
        );
    });
    report("key blinding", &ours, &arti);
}

fn arti_relay_index(ed: &[u8; 32], srv: &[u8; 32], period: &TimePeriod) -> [u8; 32] {
    let mut h = Sha3_256::default();
    h.update(b"node-idx");
    h.update(ed);
    h.update(srv);
    h.update(period.interval_num.to_be_bytes());
    h.update(u64::from(period.length_minutes).to_be_bytes());
    h.finalize().into()
}

fn arti_service_index(blinded: &[u8; 32], replica: u8, period: &TimePeriod) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"store-at-idx");
    h.update(blinded);
    h.update(u64::from(replica).to_be_bytes());
    h.update(u64::from(period.length_minutes).to_be_bytes());
    h.update(period.interval_num.to_be_bytes());
    h.finalize().into()
}

fn arti_fetch_order(relays: &[[u8; 32]], params: &HsDirParams, blinded: &[u8; 32]) -> Vec<usize> {
    let mut ring: Vec<([u8; 32], usize)> = relays
        .iter()
        .enumerate()
        .map(|(rsidx, ed)| {
            (
                arti_relay_index(ed, &params.shared_random, &params.period),
                rsidx,
            )
        })
        .collect();
    ring.sort_by_key(|(index, _)| *index);
    #[expect(
        clippy::disallowed_types,
        reason = "Arti's ring selection uses a HashSet"
    )]
    let mut selected = std::collections::HashSet::new();
    (1..=2u8)
        .flat_map(|replica| {
            let target = arti_service_index(blinded, replica, &params.period);
            let pos = ring.partition_point(|(index, _)| *index < target);
            ring[pos..]
                .iter()
                .chain(&ring[..pos])
                .filter(|(index, _)| selected.insert(*index))
                .take(3)
                .collect::<Vec<_>>()
        })
        .map(|(_, rsidx)| *rsidx)
        .collect()
}

fn hsdir_index() {
    let params = HsDirParams {
        period: TimePeriod {
            interval_num: 42,
            length_minutes: 1440,
            offset_s: 43_200,
        },
        shared_random: [0x43; 32],
        srv_start_s: 0,
        srv_end_s: 0,
    };
    let relays: Vec<[u8; 32]> = (0..RELAYS)
        .map(|i| Sponge::new(&i.to_le_bytes()).array())
        .collect();
    let blinded = [0x42; 32];
    let expected: Vec<u32> = arti_fetch_order(&relays, &params, &blinded)
        .into_iter()
        .map(|i| u32::try_from(i).expect("fits"))
        .collect();
    let ring = HsDirRing::new(params, &relays).expect("fits");
    assert_eq!(ring.fetch_order(&blinded, 2, 3), expected);
    let ours = measure(10, || {
        let ring = HsDirRing::new(params, black_box(&relays)).expect("fits");
        black_box(ring.fetch_order(&blinded, 2, 3));
    });
    let arti = measure(10, || {
        black_box(arti_fetch_order(black_box(&relays), &params, &blinded));
    });
    report("hsdir ring (8000)", &ours, &arti);
}

fn descriptor() {
    let blinded = Blinded {
        key: HSDESC1_BLINDED,
        subcredential: HSDESC1_SUBCREDENTIAL,
    };
    let now = UNIX_EPOCH + Duration::from_secs(HSDESC1_NOW_S);
    let (ours, arti) = compare(
        200,
        || {
            black_box(decode(HSDESC1.as_bytes(), &blinded, HSDESC1_NOW_S, 31).expect("valid"));
        },
        || {
            let desc = HsDesc::parse_decrypt_validate(
                HSDESC1,
                &HSDESC1_BLINDED.into(),
                &Subcredential::from(HSDESC1_SUBCREDENTIAL),
                None,
            )
            .expect("valid");
            desc.check_valid_at(&now).expect("timely");
            black_box(desc);
        },
    );
    report("descriptor decode", &ours, &arti);
    let outer = Outer::parse(HSDESC1).expect("outer");
    let verified = outer.verify().expect("signed");
    let middle_text = verified.decrypt(&HSDESC1_SUBCREDENTIAL).expect("middle");
    let middle_text = std::str::from_utf8(&middle_text).expect("UTF-8");
    let middle = Middle::parse(middle_text).expect("middle");
    let inner_text = middle
        .decrypt(verified, &HSDESC1_SUBCREDENTIAL)
        .expect("inner");
    let inner_text = std::str::from_utf8(&inner_text).expect("UTF-8");
    let inner = Inner::parse(inner_text).expect("inner");
    let parts = [
        (
            "outer parse",
            measure(200, || drop(black_box(Outer::parse(HSDESC1)))),
        ),
        (
            "both layers decrypt",
            measure(200, || {
                black_box(verified.decrypt(&HSDESC1_SUBCREDENTIAL));
                black_box(middle.decrypt(verified, &HSDESC1_SUBCREDENTIAL));
            }),
        ),
        (
            "middle parse",
            measure(200, || drop(black_box(Middle::parse(middle_text)))),
        ),
        (
            "inner parse",
            measure(200, || drop(black_box(Inner::parse(inner_text)))),
        ),
        (
            "signatures",
            measure(200, || {
                black_box(outer.verify().is_some() && inner.certs_verify());
            }),
        ),
    ];
    for (name, part) in &parts {
        println!(
            "  descriptor {name:<20} ours {:>10.0} ns {:>8} B peak",
            part.nanos_per_op, part.peak_bytes
        );
    }
}

fn hs_ntor() {
    let mut keys = Sponge::new(b"keys");
    let service_secret = curve25519::StaticSecret::from(keys.array::<32>());
    let enc_key = curve25519::PublicKey::from(&service_secret);
    let auth = ed25519::Keypair::from_bytes(&keys.array::<32>());
    let subcredential = keys.array::<32>();
    let service = ServiceKeys {
        enc_key: enc_key.to_bytes(),
        auth_key: auth.verifying_key().to_bytes(),
        subcredential,
    };
    let auth_key: HsIntroPtSessionIdKey = auth.verifying_key().into();
    let info = HsNtorServiceInfo::new(
        HsSvcNtorKey::from(enc_key),
        auth_key.clone(),
        Subcredential::from(subcredential),
    );
    let header = introduce1_header(&service.auth_key);
    let plaintext = [0x55u8; 370];
    let arti_client = HsNtorClientState::new(&mut Sponge::new(b"client"), info.clone());
    let body = arti_client
        .client_send_intro(&header, &plaintext)
        .expect("encrypts");
    let keypair = HsSvcNtorKeypair::from_secret_key(service_secret.into());
    let (_, reply, _) = server_receive_intro(
        &mut Sponge::new(b"service"),
        &keypair,
        &auth_key,
        &[Subcredential::from(subcredential)],
        &header,
        &body,
    )
    .expect("service accepts");
    let x = Sponge::new(b"client").array::<32>();
    let ours = measure(500, || {
        let client = HsNtorClient::start(service, black_box(x));
        let mut out = Vec::new();
        let sent = client.encrypt(&header, &plaintext, &mut out);
        let mut material = [0u8; MATERIAL_LEN];
        sent.finish(&reply).expect("accepts").squeeze(&mut material);
        black_box((out, material));
    });
    let arti = measure(500, || {
        let client = HsNtorClientState::new(&mut Sponge::new(b"client"), info.clone());
        let out = client
            .client_send_intro(&header, &plaintext)
            .expect("encrypts");
        let keys = client.client_receive_rend(&reply).expect("accepts");
        black_box((out, keys.expand(MATERIAL_LEN).expect("SHAKE")));
    });
    report("hs-ntor client", &ours, &arti);
}

type Pair = CryptStatePair<Aes256Ctr, ArtiSha3>;

fn virtual_hop() {
    let material = Sponge::new(b"hop").array::<MATERIAL_LEN>();
    let plain: Vec<Body> = (0..CELLS)
        .map(|i| Sponge::new(&i.to_le_bytes()).array())
        .collect();
    let (_, mut service_inbound, _) = Pair::initialize(&material)
        .expect("148")
        .split_relay_layer();
    let inbound: Vec<Body> = plain
        .iter()
        .map(|body| {
            let mut cell = RelayCellBody::from(Box::new(*body));
            service_inbound.originate(ChanCmd::RELAY, &mut cell);
            cell.as_ref().try_into().expect("509")
        })
        .collect();
    let (ours_out, arti_out) = compare(
        5,
        || {
            let (mut layer, _) = HsLayer::new(&material);
            let mut body = [0u8; 509];
            for cell in &plain {
                body.copy_from_slice(cell);
                black_box(layer.originate(&mut body));
            }
        },
        || {
            let (mut layer, _, _) = Pair::initialize(&material)
                .expect("148")
                .split_client_layer();
            let mut cell = RelayCellBody::from(Box::new([0u8; 509]));
            for body in &plain {
                cell.as_mut().copy_from_slice(body);
                black_box(layer.originate_for(ChanCmd::RELAY, &mut cell));
            }
        },
    );
    report("virtual hop out (1000)", &ours_out, &arti_out);
    let (ours_in, arti_in) = compare(
        5,
        || {
            let (mut layer, _) = HsLayer::new(&material);
            let mut body = [0u8; 509];
            for cell in &inbound {
                body.copy_from_slice(cell);
                black_box(layer.decrypt(&mut body).expect("recognized"));
            }
        },
        || {
            let (_, mut layer, _) = Pair::initialize(&material)
                .expect("148")
                .split_client_layer();
            let mut cell = RelayCellBody::from(Box::new([0u8; 509]));
            for body in &inbound {
                cell.as_mut().copy_from_slice(body);
                black_box(
                    layer
                        .decrypt_inbound(ChanCmd::RELAY, &mut cell)
                        .expect("recognized"),
                );
            }
        },
    );
    report("virtual hop in (1000)", &ours_in, &arti_in);
}

struct HopCells {
    material: [u8; MATERIAL_LEN],
    plain: Vec<Body>,
    inbound: Vec<Body>,
}

fn hop_cells() -> HopCells {
    let material = Sponge::new(b"hop").array::<MATERIAL_LEN>();
    let plain: Vec<Body> = (0..CELLS)
        .map(|i| Sponge::new(&i.to_le_bytes()).array())
        .collect();
    let (_, mut service_inbound, _) = Pair::initialize(&material)
        .expect("148")
        .split_relay_layer();
    let inbound = plain
        .iter()
        .map(|body| {
            let mut cell = RelayCellBody::from(Box::new(*body));
            service_inbound.originate(ChanCmd::RELAY, &mut cell);
            cell.as_ref().try_into().expect("509")
        })
        .collect();
    HopCells {
        material,
        plain,
        inbound,
    }
}

fn ops(op: &str, count: usize) {
    let period = TimePeriod {
        interval_num: 1234,
        length_minutes: 1440,
        offset_s: 43_200,
    };
    let arti_period = tor_hscrypto::time::TimePeriod::new(
        Duration::from_hours(24),
        UNIX_EPOCH + Duration::from_secs(106_710_633),
        Duration::from_hours(12),
    )
    .expect("period");
    let key = HsIdKey::try_from(HsId::from(IDENTITY)).expect("valid");
    let cells = hop_cells();
    for _ in 0..count {
        match op {
            "blind-ours" => {
                black_box(blind(black_box(&IDENTITY), &period).expect("valid"));
            }
            "blind-arti" => {
                black_box(
                    black_box(&key)
                        .compute_blinded_key(arti_period)
                        .expect("valid"),
                );
            }
            "hop-out-ours" => {
                let (mut layer, _) = HsLayer::new(&cells.material);
                let mut body = [0u8; 509];
                for cell in &cells.plain {
                    body.copy_from_slice(cell);
                    black_box(layer.originate(&mut body));
                }
            }
            "hop-out-arti" => {
                let (mut layer, _, _) = Pair::initialize(&cells.material)
                    .expect("148")
                    .split_client_layer();
                let mut cell = RelayCellBody::from(Box::new([0u8; 509]));
                for body in &cells.plain {
                    cell.as_mut().copy_from_slice(body);
                    black_box(layer.originate_for(ChanCmd::RELAY, &mut cell));
                }
            }
            "hop-in-ours" => {
                let (mut layer, _) = HsLayer::new(&cells.material);
                let mut body = [0u8; 509];
                for cell in &cells.inbound {
                    body.copy_from_slice(cell);
                    black_box(layer.decrypt(&mut body).expect("recognized"));
                }
            }
            "hop-in-arti" => {
                let (_, mut layer, _) = Pair::initialize(&cells.material)
                    .expect("148")
                    .split_client_layer();
                let mut cell = RelayCellBody::from(Box::new([0u8; 509]));
                for body in &cells.inbound {
                    cell.as_mut().copy_from_slice(body);
                    black_box(
                        layer
                            .decrypt_inbound(ChanCmd::RELAY, &mut cell)
                            .expect("recognized"),
                    );
                }
            }
            _ => panic!("no op {op}"),
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if let [_, mode, op, count, ..] = args.as_slice()
        && mode == "ops"
    {
        ops(op, count.parse().expect("a count"));
        return;
    }
    address();
    blinding();
    hsdir_index();
    descriptor();
    hs_ntor();
    virtual_hop();
}
