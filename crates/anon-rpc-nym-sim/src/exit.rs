use std::collections::{BTreeMap, VecDeque};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr};

use anon_rpc_nym::address::Recipient;
use anon_rpc_nym::fragment::{self, Reassembly};
use anon_rpc_nym::lioness;
use anon_rpc_nym::packet::{ACK_LEN, CONTENT_LEN, DELIVERED_LEN, PLAINTEXT_LEN};
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::sphinx::{PAYLOAD_OVERHEAD, frame_payload};
use tcpip::sim::peer::{Peer, PeerConfig, Service};

use crate::mixnode::payload_key;
use crate::names;

const BLOCK_LEN: usize = 460;
const RESERVE: usize = 10;
const WANTED: u32 = 20;
const ASK_AGAIN: u64 = 10_000_000_000;
const BUNDLE_LEN_MAX: usize = 1500;
const FLIGHT_BYTES: u32 = 1 << 20;

pub const CLIENT_V4: Ipv4Addr = Ipv4Addr::new(10, 0, 3, 7);
pub const CLIENT_V6: Ipv6Addr = Ipv6Addr::new(0xfc00, 0, 0, 0, 0, 0, 3, 7);

const SERVER_V6: Ipv6Addr = Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 9);

struct Block {
    rotation: u8,
    bytes: Vec<u8>,
}

pub struct Outgoing {
    pub first: [u8; 32],
    pub rotation: u8,
    pub packet: Vec<u8>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Manner {
    #[default]
    Honest,
    AcceptsThenDropsAll,
    NeverAnswers,
    Refuses,
    AnswersWrongRequestFirst,
    SendsTwice,
    AsksAsStranger,
    LosesFirstLookup,
    LosesTwoLookups,
    ForgesLookupFirst,
    StrangerAnswersFirst,
}

fn peer(server: SocketAddr, seed: u64, rto_ms: u64) -> Peer {
    let ipv4 = match server {
        SocketAddr::V4(server) => *server.ip(),
        SocketAddr::V6(_) => Ipv4Addr::new(192, 0, 2, 9),
    };
    let config = PeerConfig {
        ipv4,
        ipv6: SERVER_V6,
        mss: 1460,
        window_bytes: 65_536,
        window_shift: Some(4),
        sack: true,
        rto_ms,
        flight_bytes: FLIGHT_BYTES,
        isn_near_wrap: seed.is_multiple_of(2),
        udp_echo_port: None,
        answers_ping: true,
    };
    let mut peer = Peer::new(config, seed);
    peer.listen(server.port(), Service::Serve);
    peer
}

struct Caller {
    blocks: VecDeque<Block>,
    queue: VecDeque<Vec<u8>>,
    stream: Option<[u8; 8]>,
    asked_at: Option<u64>,
    peer: Peer,
    datagrams: VecDeque<Vec<u8>>,
}

impl Caller {
    fn new(server: SocketAddr, seed: u64, rto_ms: u64) -> Self {
        Self {
            blocks: VecDeque::new(),
            queue: VecDeque::new(),
            stream: None,
            asked_at: None,
            peer: peer(server, seed, rto_ms),
            datagrams: VecDeque::new(),
        }
    }
}

pub struct Exit {
    private: [u8; 32],
    pub recipient: Recipient,
    rng: Drbg,
    reassembly: Reassembly,
    server: SocketAddr,
    seed: u64,
    rto_ms: u64,
    tag: [u8; 16],
    caller: Caller,
    others: BTreeMap<[u8; 16], Caller>,
    fresh: Option<u8>,
    pub manner: Manner,
    pub connects: u32,
    pub lookups: u32,
    lookups_before: u32,
    pub starved: u64,
    pub blocks_least: usize,
    pub blocks_most: usize,
    pub packets_made: u64,
    pub heard_data_at: u64,
}

impl Exit {
    pub fn new(
        rng: &mut Drbg,
        gateway: [u8; 32],
        server: SocketAddr,
        seed: u64,
        rto_ms: u64,
    ) -> Self {
        let private = rng.array();
        let key = ed25519::SigningKey::from_seed(&rng.array());
        Self {
            recipient: Recipient {
                identity: *key.public_key(),
                encryption: x25519::x25519_base(&private),
                gateway,
            },
            private,
            rng: Drbg::new(&rng.array()),
            reassembly: Reassembly::default(),
            server,
            seed,
            rto_ms,
            tag: [0; 16],
            caller: Caller::new(server, seed, rto_ms),
            others: BTreeMap::new(),
            fresh: None,
            manner: Manner::Honest,
            connects: 0,
            lookups: 0,
            lookups_before: 0,
            starved: 0,
            blocks_least: usize::MAX,
            blocks_most: 0,
            packets_made: 0,
            heard_data_at: 0,
        }
    }

    fn serve(&mut self, tag: [u8; 16]) {
        if tag == self.tag {
            return;
        }
        let (server, seed, rto_ms) = (self.server, self.seed, self.rto_ms);
        let next = self.others.remove(&tag);
        let next = next.unwrap_or_else(|| Caller::new(server, seed, rto_ms));
        let last = std::mem::replace(&mut self.caller, next);
        self.others
            .insert(std::mem::replace(&mut self.tag, tag), last);
    }

    pub fn next_deadline(&self) -> u64 {
        let others = self.others.values();
        let callers = others.chain([&self.caller]);
        callers.fold(u64::MAX, |at, caller| at.min(caller.peer.next_deadline()))
    }

    pub fn rotate(&mut self, fresh: u8) {
        self.fresh = Some(fresh);
    }

    pub fn drop_stale(&mut self) -> usize {
        let fresh = self.fresh;
        self.caller
            .blocks
            .retain(|block| Some(block.rotation) == fresh);
        self.caller.blocks.len()
    }

    pub fn receive(&mut self, delivered: &[u8], now: u64) {
        let (ephemeral, sealed) = delivered.split_first_chunk::<32>().expect("a key");
        let shared = x25519::x25519(&self.private, ephemeral);
        let mut key = [0u8; 32];
        blake3::hkdf(Some(&[]), &shared, &[], &mut key).expect("one output");
        let mut content: [u8; CONTENT_LEN] = sealed.try_into().expect("a fragment");
        apply(&key[..16], &mut content);
        let Ok(Some(padded)) = self.reassembly.insert(&content, now) else {
            return;
        };
        let end = padded
            .iter()
            .rposition(|byte| *byte != 0)
            .expect("a marker");
        self.on_message(&padded[..end], now);
    }

    fn on_message(&mut self, message: &[u8], now: u64) {
        assert_eq!(message[0], 1, "a repliable message");
        self.serve(message[1..17].try_into().expect("a sender tag"));
        let (kind, body) = (message[17], &message[18..]);
        let count = usize::from(u16::from_be_bytes([body[0], body[1]]));
        let (blocks, data) = body[4..].split_at(count * BLOCK_LEN);
        for bytes in blocks.chunks(BLOCK_LEN) {
            self.caller.blocks.push_back(Block {
                rotation: body[3],
                bytes: bytes.to_vec(),
            });
        }
        if count > 0 {
            self.caller.asked_at = None;
        }
        if kind == 3 {
            self.on_frame(data, now);
        }
    }

    fn on_frame(&mut self, frame: &[u8], now: u64) {
        let stream: [u8; 8] = frame[2..10].try_into().expect("a stream id");
        if frame.len() == 16 {
            return;
        }
        let body = &frame[16..];
        if body[2] == 1 {
            self.connects += 1;
            self.lookups_before = self.lookups;
            self.caller.stream = Some(stream);
            self.heard_data_at = now;
            self.answer_connect(&body[4..]);
        } else if self.caller.stream.is_some() && self.manner != Manner::AcceptsThenDropsAll {
            self.heard_data_at = now;
            let skip = if body[3] == 251 { 6 } else { 4 };
            self.on_packet(&body[skip + 2..], now);
        }
    }

    fn on_packet(&mut self, packet: &[u8], now: u64) {
        let Some(asked) = names::asked(packet) else {
            self.caller.peer.receive(packet, now);
            return;
        };
        let SocketAddr::V4(server) = self.server else {
            return;
        };
        let answers = asked.answers(
            self.manner,
            self.lookups - self.lookups_before,
            *server.ip(),
            SERVER_V6,
        );
        self.lookups += 1;
        self.caller.datagrams.extend(answers);
    }

    pub fn violations(&self) -> Vec<String> {
        let others = self.others.values();
        let callers = others.chain([&self.caller]);
        callers
            .flat_map(|caller| caller.peer.violations().to_vec())
            .collect()
    }

    fn answer_connect(&mut self, request: &[u8]) {
        let len = match request[0] {
            253 => 9,
            252 => 5,
            251 => 3,
            _ => 1,
        };
        let ok = |request: &[u8]| {
            let mut reply = vec![10, 1, 0];
            reply.extend_from_slice(request);
            reply.push(0);
            reply.extend_from_slice(&CLIENT_V4.octets());
            reply.extend_from_slice(&CLIENT_V6.octets());
            reply.extend_from_slice(&[251, 0x05, 0xdc]);
            reply
        };
        match self.manner {
            Manner::NeverAnswers => {}
            Manner::Refuses => {
                let reply = [&[10, 1, 0][..], &request[..len], &[1, 0]].concat();
                self.queue_frame(&reply);
            }
            Manner::AnswersWrongRequestFirst => self.queue_frame(&ok(&[7])),
            _ => self.queue_frame(&ok(&request[..len])),
        }
    }

    fn queue_frame(&mut self, content: &[u8]) {
        let Some(stream) = self.caller.stream else {
            return;
        };
        let mut message = vec![2, 0, 3, 0];
        message.extend_from_slice(&stream);
        message.extend_from_slice(&[1, 0, 0, 0, 0, 0]);
        message.extend_from_slice(content);
        self.caller.queue.push_back(message);
    }

    fn take_packets(&mut self, now: u64) {
        let mut bundle = Vec::new();
        let mut packet = [0u8; 1500];
        loop {
            let len = match self.caller.datagrams.pop_front() {
                Some(datagram) => {
                    packet[..datagram.len()].copy_from_slice(&datagram);
                    datagram.len()
                }
                None => match self.caller.peer.poll_transmit(&mut packet, now) {
                    Some(len) => len,
                    None => break,
                },
            };
            if bundle.len() + 2 + len > BUNDLE_LEN_MAX && !bundle.is_empty() {
                self.queue_bundle(&std::mem::take(&mut bundle));
            }
            self.packets_made += 1;
            bundle.extend_from_slice(&u16::try_from(len).expect("a short packet").to_be_bytes());
            bundle.extend_from_slice(&packet[..len]);
        }
        if !bundle.is_empty() {
            self.queue_bundle(&bundle);
        }
    }

    fn queue_bundle(&mut self, bundle: &[u8]) {
        let mut content = vec![9, 0];
        if bundle.len() <= 250 {
            content.push(u8::try_from(bundle.len()).expect("a short bundle"));
        } else {
            content.push(251);
            content.extend_from_slice(
                &u16::try_from(bundle.len())
                    .expect("a short bundle")
                    .to_be_bytes(),
            );
        }
        content.extend_from_slice(bundle);
        self.queue_frame(&content);
    }

    pub fn poll(&mut self, now: u64) -> Vec<Outgoing> {
        let mut tags: Vec<_> = self.others.keys().copied().collect();
        tags.push(self.tag);
        let mut out = Vec::new();
        for tag in tags {
            self.serve(tag);
            out.append(&mut self.poll_caller(now));
        }
        out
    }

    fn poll_caller(&mut self, now: u64) -> Vec<Outgoing> {
        self.take_packets(now);
        let may_ask = self.caller.asked_at.is_none_or(|at| now > at + ASK_AGAIN);
        let mut out = Vec::new();
        while let Some(message) = self.caller.queue.front() {
            let pieces = usize::from(fragment::pieces(message.len()).expect("a short reply"));
            if self.caller.blocks.len() < RESERVE + pieces {
                self.starved += 1;
                break;
            }
            let message = self.caller.queue.pop_front().expect("a reply");
            self.seal(&message, &mut out);
            if self.manner == Manner::AsksAsStranger {
                self.ask([7; 96], 50, &mut out);
            }
        }
        self.blocks_most = self.blocks_most.max(self.caller.blocks.len());
        if self.caller.stream.is_some() {
            self.blocks_least = self.blocks_least.min(self.caller.blocks.len());
        }
        if self.caller.blocks.len() < 2 * RESERVE && may_ask && !self.caller.blocks.is_empty() {
            self.caller.asked_at = Some(now);
            let Recipient {
                identity,
                encryption,
                gateway,
            } = self.recipient;
            let from = [identity, encryption, gateway].concat();
            self.ask(from.try_into().expect("an address"), WANTED, &mut out);
        }
        out
    }

    fn ask(&mut self, from: [u8; 96], amount: u32, out: &mut Vec<Outgoing>) {
        let request = [&[2, 1][..], &from, &amount.to_be_bytes()].concat();
        self.seal(&request, out);
    }

    fn seal(&mut self, message: &[u8], out: &mut Vec<Outgoing>) {
        let set = fragment::set_id(&mut self.rng);
        let mut contents = Vec::new();
        fragment::split(set, message, |_, content| contents.push(content)).expect("short");
        if self.manner == Manner::SendsTwice {
            contents.extend(contents.clone());
        }
        for mut content in contents {
            let fresh = self
                .caller
                .blocks
                .iter()
                .position(|block| self.fresh.is_none_or(|fresh| block.rotation == fresh));
            let Some(block) = self.caller.blocks.remove(fresh.unwrap_or(0)) else {
                return;
            };
            let (key, rest) = block.bytes.split_at(16);
            let (header, rest) = rest.split_at(348);
            let (first, seeds) = rest.split_at(32);
            apply(key, &mut content[..]);
            let mut payload = vec![0u8; PLAINTEXT_LEN + PAYLOAD_OVERHEAD];
            let plaintext = frame_payload(&mut payload, PLAINTEXT_LEN);
            let (filler, delivered) = plaintext.split_at_mut(ACK_LEN);
            self.rng.fill(filler);
            assert_eq!(delivered.len(), DELIVERED_LEN);
            delivered[..32].copy_from_slice(&blake3::hash(key));
            delivered[32..].copy_from_slice(&content[..]);
            for seed in seeds.chunks(16).rev() {
                lioness::encrypt(&payload_key(seed), &mut payload);
            }
            out.push(Outgoing {
                first: first.try_into().expect("an address"),
                rotation: block.rotation,
                packet: [header, &payload].concat(),
            });
        }
    }
}

fn apply(key: &[u8], data: &mut [u8]) {
    let key: &[u8; 16] = key.try_into().expect("a stream key");
    aes_gcm::ctr::Aes128Ctr::new(key, &[0; 16]).apply(data);
}
