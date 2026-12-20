use anon_rpc_tor::cell::{self, CIRC_ID_LEN, Command};
use anon_rpc_tor::circuit::HopKey;
use anon_rpc_tor::crypt::TOR1_MATERIAL_LEN;
use anon_rpc_tor::handshake::{FAST_KEY_LEN, kdf_tor};
use anon_rpc_tor::mux::{Mux, Note};
use anon_rpc_tor::relay::{self, RelayCommand};
use anon_rpc_tor::rng::Drbg;
use anon_rpc_tor::stream::Kind;
use tor_cell::chancell::ChanCmd;
use tor_llcrypto::cipher::aes::Aes128Ctr;
use tor_llcrypto::d::Sha1;
use tor_proto::bench_utils::tor1::{CryptStatePair, RelayInbound};
use tor_proto::bench_utils::{CryptInit, InboundRelayLayer, RelayCellBody, RelayLayer};

use crate::meter::{Meter, keep};

type Pair = CryptStatePair<Aes128Ctr, Sha1>;
const CELLS: usize = 4_096;
const CHUNK_CELLS: usize = 32;
const CIRCUITS: usize = 128;
const STREAMS: usize = 256;

pub struct Session {
    pub mux: Mux,
    pub circ_id: u32,
    pub stream_id: u16,
    relay: RelayInbound<Aes128Ctr, Sha1>,
    rng: Drbg,
}

fn originate(session: &mut Session, command: RelayCommand, data: &[u8], out: &mut Vec<u8>) {
    let body = relay::encode(command, session.stream_id, data, &mut session.rng);
    let mut cell = RelayCellBody::from(Box::new(body));
    session.relay.originate(ChanCmd::RELAY, &mut cell);
    cell::encode_fixed(session.circ_id, Command::Relay, cell.as_ref(), out);
}

fn open_circuit(mux: &mut Mux, rng: &mut Drbg) -> (u32, RelayInbound<Aes128Ctr, Sha1>) {
    let mut out = Vec::new();
    let circ_id = mux
        .create(HopKey::Fast, &[], rng, &mut out)
        .expect("room")
        .expect("ok");
    let (create, _) = cell::decode(&out, CIRC_ID_LEN).expect("ok").expect("whole");
    let mut seed = [0u8; 2 * FAST_KEY_LEN];
    seed[..FAST_KEY_LEN].copy_from_slice(&create.body[..FAST_KEY_LEN]);
    seed[FAST_KEY_LEN..].fill(0x5a);
    let mut material = [0u8; FAST_KEY_LEN + TOR1_MATERIAL_LEN];
    kdf_tor(&seed, &mut material);
    let mut reply = seed[FAST_KEY_LEN..].to_vec();
    reply.extend_from_slice(&material[..FAST_KEY_LEN]);
    let mut created = Vec::new();
    cell::encode_fixed(circ_id, Command::CreatedFast, &reply, &mut created);
    mux.receive(&created).expect("room");
    let note = mux.next(&mut out).expect("ok");
    assert!(matches!(note, Some(Note::Extended { hop: 0, .. })));
    let pair = Pair::initialize(&material[FAST_KEY_LEN..]).expect("92 bytes");
    (circ_id, pair.split_relay_layer().1)
}

pub fn session() -> Session {
    let mut rng = Drbg::new(&[9; 64]);
    let mut mux = Mux::new();
    let (circ_id, relay) = open_circuit(&mut mux, &mut rng);
    let stream_id = mux
        .tunnel(circ_id)
        .expect("open")
        .streams
        .open(Kind::Data, 0)
        .expect("room");
    let mut session = Session {
        mux,
        circ_id,
        stream_id,
        relay,
        rng,
    };
    let mut connected = Vec::new();
    originate(&mut session, RelayCommand::Connected, &[], &mut connected);
    session.mux.receive(&connected).expect("room");
    let note = session.mux.next(&mut Vec::new()).expect("ok");
    assert!(matches!(note, Some(Note::Connected { .. })));
    session
}

fn inbound_stream() -> Vec<u8> {
    let mut session = session();
    let mut bytes = Vec::new();
    for i in 0..CELLS {
        originate(
            &mut session,
            RelayCommand::Data,
            &[i.to_le_bytes()[0]; 498],
            &mut bytes,
        );
    }
    bytes
}

pub fn run(meter: &Meter) {
    let bytes = inbound_stream();
    let mut read = Vec::new();
    let mut out = Vec::new();
    meter.compare(
        "mux setup (1 hop, 1 stream)",
        1,
        &mut [("ours", &mut || {
            keep(session());
        })],
    );
    meter.compare(
        "mux inbound DATA (incl. setup)",
        CELLS as u64,
        &mut [("ours", &mut || {
            let mut s = session();
            for chunk in bytes.chunks(CHUNK_CELLS * cell::FIXED_CELL_LEN) {
                s.mux.receive(chunk).expect("room");
                while let Some(note) = s.mux.next(&mut out).expect("ok") {
                    keep(note);
                }
                read.clear();
                let tunnel = s.mux.tunnel(s.circ_id).expect("open");
                tunnel.streams.read(s.stream_id, &mut read, usize::MAX);
            }
            assert_eq!(out.len(), 0);
        })],
    );
    outbound(meter);
    memory(meter);
}

fn outbound(meter: &Meter) {
    let mut s = session();
    let data = [0x62u8; 498];
    let mut out = Vec::new();
    meter.compare(
        "circuit outbound DATA 1 hop",
        CHUNK_CELLS as u64,
        &mut [("ours", &mut || {
            out.clear();
            let tunnel = s.mux.tunnel(s.circ_id).expect("open");
            for _ in 0..CHUNK_CELLS {
                let tag = tunnel
                    .circuit
                    .send(
                        0,
                        RelayCommand::Data,
                        s.stream_id,
                        keep(&data),
                        &mut s.rng,
                        &mut out,
                    )
                    .expect("open");
                keep(tag);
            }
        })],
    );
}

fn memory(meter: &Meter) {
    meter.compare(
        "mux memory per circuit",
        CIRCUITS as u64,
        &mut [("ours", &mut || {
            let mut rng = Drbg::new(&[3; 64]);
            let mut mux = Mux::new();
            for _ in 0..CIRCUITS {
                keep(open_circuit(&mut mux, &mut rng));
            }
            keep(mux);
        })],
    );
    meter.compare(
        "stream memory per stream",
        STREAMS as u64,
        &mut [("ours", &mut || {
            let mut s = session();
            let tunnel = s.mux.tunnel(s.circ_id).expect("open");
            for _ in 0..STREAMS - 1 {
                keep(tunnel.streams.open(Kind::Data, 0).expect("room"));
            }
            keep(s);
        })],
    );
}
