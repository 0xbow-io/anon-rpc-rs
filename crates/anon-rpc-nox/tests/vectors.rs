#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    reason = "a vector that does not match fails the test loudly"
)]

use anon_rpc_nox::claim::{self, push_hex};
use anon_rpc_nox::lioness::{self, LionessKeys};
use anon_rpc_nox::payload::{
    self, Fin, RejectCode, TunnelReply, TunnelRequest, decode_service_response,
    decode_tunnel_reply, encode_tunnel_reply,
};
use anon_rpc_nox::primitives::sha256_public;
use anon_rpc_nox::rng::Entropy;
use anon_rpc_nox::sphinx::node::{Peeled, peel};
use anon_rpc_nox::sphinx::{FinalFill, HEADER_LEN, Hop, build_forward_filled};
use anon_rpc_nox::surb::{self, Surb};
use anon_rpc_nox::topology::fingerprint;

const VECTORS: &str = include_str!("vectors/nox.txt");

struct Tape {
    label: Vec<u8>,
    counter: u64,
    block: [u8; 32],
    used: usize,
}

impl Tape {
    fn new(label: &str) -> Tape {
        Tape {
            label: label.as_bytes().to_vec(),
            counter: 0,
            block: [0; 32],
            used: 32,
        }
    }
}

impl Entropy for Tape {
    fn fill(&mut self, out: &mut [u8]) {
        for byte in out {
            if self.used == 32 {
                self.block = sha256_public(&[&self.label, &self.counter.to_be_bytes()]);
                self.counter += 1;
                self.used = 0;
            }
            *byte = self.block[self.used];
            self.used += 1;
        }
    }
}

fn get(name: &str) -> &'static str {
    VECTORS
        .lines()
        .find_map(|line| line.strip_prefix(name)?.strip_prefix(' '))
        .unwrap_or_else(|| panic!("no vector {name}"))
}

fn hex(bytes: &[u8]) -> String {
    let mut out = Vec::new();
    push_hex(&mut out, bytes);
    String::from_utf8(out).unwrap()
}

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len() / 2)
        .map(|at| u8::from_str_radix(&text[2 * at..2 * at + 2], 16).unwrap())
        .collect()
}

fn sha(bytes: &[u8]) -> String {
    hex(&sha256_public(&[bytes]))
}

fn tape_bytes(label: &str, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    Tape::new(label).fill(&mut out);
    out
}

fn secret(index: usize) -> [u8; 32] {
    tape_bytes(&format!("node {index}"), 32).try_into().unwrap()
}

fn address(index: usize, len: usize) -> Vec<u8> {
    let mut out = format!("/ip4/203.0.113.{index}/tcp/9000/p2p/12D3KooW").into_bytes();
    let alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    for byte in tape_bytes(&format!("address {index}"), len) {
        if out.len() >= len {
            break;
        }
        out.push(alphabet[usize::from(byte) % alphabet.len()]);
    }
    out.truncate(len);
    out
}

struct Route {
    nodes: Vec<usize>,
    keys: Vec<[u8; 32]>,
    addresses: Vec<Vec<u8>>,
}

impl Route {
    fn of(name: &str) -> Route {
        let list = |key: &str| -> Vec<usize> {
            get(&format!("{name}.{key}"))
                .split(',')
                .map(|item| item.parse().unwrap())
                .collect()
        };
        let nodes = list("nodes");
        let lens = list("address_lens");
        Route {
            keys: nodes
                .iter()
                .map(|n| x25519::x25519_base(&secret(*n)))
                .collect(),
            addresses: nodes
                .iter()
                .zip(&lens)
                .map(|(n, len)| address(*n, *len))
                .collect(),
            nodes,
        }
    }

    fn hops(&self) -> Vec<Hop<'_>> {
        self.keys
            .iter()
            .zip(&self.addresses)
            .map(|(key, address)| Hop { key, address })
            .collect()
    }
}

fn check_peel(name: &str, route: &Route, mut packet: Vec<u8>) -> Vec<u8> {
    for (hop, node) in route.nodes.iter().enumerate() {
        match peel(&secret(*node), &mut packet).unwrap() {
            Peeled::Relay { next, v2 } => {
                assert_eq!(
                    hex(&next),
                    get(&format!("{name}.hop{hop}.next")),
                    "{name} hop {hop}"
                );
                assert_eq!(v2.to_string(), get(&format!("{name}.hop{hop}.v2")));
                assert_eq!(
                    hex(&packet[..HEADER_LEN]),
                    get(&format!("{name}.hop{hop}.header"))
                );
                assert_eq!(
                    sha(&packet[HEADER_LEN..]),
                    get(&format!("{name}.hop{hop}.body"))
                );
            }
            Peeled::Final { v2, delivery_id } => {
                assert_eq!(v2.to_string(), get(&format!("{name}.final.v2")));
                assert_eq!(hex(&delivery_id), get(&format!("{name}.final.delivery")));
                assert_eq!(
                    sha(&packet[HEADER_LEN..]),
                    get(&format!("{name}.final.body"))
                );
                return packet.split_off(HEADER_LEN);
            }
        }
    }
    panic!("{name}: no hop delivered");
}

#[test]
fn lioness_matches_nox_crypto() {
    let _dit = ecc_field::dit::Guard::set();
    for len in [33, 100, 4096, 32_296] {
        let name = format!("lioness{len}");
        let pi: [u8; 32] = tape_bytes(&format!("{name} pi"), 32).try_into().unwrap();
        let mut data = tape_bytes(&format!("{name} data"), len);
        let keys = LionessKeys::from_pi(&pi);
        lioness::encrypt(&keys, &mut data).unwrap();
        assert_eq!(sha(&data), get(&format!("{name}.out")), "{name}");
        lioness::decrypt(&keys, &mut data).unwrap();
        assert_eq!(data, tape_bytes(&format!("{name} data"), len));
    }
}

#[test]
fn forward_packets_match_nox_crypto() {
    let _dit = ecc_field::dit::Guard::set();
    for name in ["fwd1", "fwd2", "fwd3", "fwd3zero", "fwd4"] {
        let route = Route::of(name);
        let len: usize = get(&format!("{name}.payload_len")).parse().unwrap();
        let fill = if get(&format!("{name}.zero")) == "true" {
            FinalFill::Zero
        } else {
            FinalFill::Random
        };
        let payload = tape_bytes(&format!("{name} payload"), len);
        let mut tape = Tape::new(name);
        let packet = build_forward_filled(&route.hops(), &payload, 1, &mut tape, fill).unwrap();
        assert_eq!(
            hex(&packet[..HEADER_LEN]),
            get(&format!("{name}.packet.header")),
            "{name}"
        );
        assert_eq!(
            sha(&packet[HEADER_LEN..]),
            get(&format!("{name}.packet.body")),
            "{name}"
        );
        let body = check_peel(name, &route, packet);
        assert_eq!(&body[..len], &payload[..]);
    }
}

#[test]
fn reply_blocks_match_nox_crypto() {
    let _dit = ecc_field::dit::Guard::set();
    for name in ["surb2", "surb3", "surb1"] {
        let route = Route::of(name);
        let mut tape = Tape::new(name);
        let (block, recovery) = surb::new_v2(&route.hops(), 1, &mut tape).unwrap();
        let mut encoded = Vec::new();
        block.encode(&mut encoded);
        assert_eq!(encoded.len(), block.encoded_len());
        assert_eq!(hex(&encoded), get(&format!("{name}.surb")), "{name}");
        let (decoded, used) = Surb::decode(&encoded).unwrap();
        assert_eq!(used, encoded.len());
        let mut again = Vec::new();
        decoded.encode(&mut again);
        assert_eq!(again, encoded);
        assert_eq!(
            hex(&recovery.delivery_id),
            get(&format!("{name}.recovery.id"))
        );
        let len: usize = get(&format!("{name}.message_len")).parse().unwrap();
        let message = tape_bytes(&format!("{name} message"), len);
        let sealed = block.seal(&message).unwrap();
        assert_eq!(
            hex(&sealed[..HEADER_LEN]),
            get(&format!("{name}.sealed.header"))
        );
        assert_eq!(
            sha(&sealed[HEADER_LEN..]),
            get(&format!("{name}.sealed.body"))
        );
        let mut body = check_peel(name, &route, sealed);
        let opened = recovery.open(&mut body).unwrap();
        assert_eq!(&body[..opened], &message[..]);
    }
}

fn tunnel_id() -> [u8; 16] {
    tape_bytes("tunnel id", 16).try_into().unwrap()
}

fn encode_tunnel(seq: u32, open: bool, data: &[u8], close: bool) -> Vec<u8> {
    let request = TunnelRequest {
        tunnel_id: tunnel_id(),
        seq,
        open: open.then_some(("arb-sepolia.example.org", 443)),
        ack_offset: u64::from(seq) * 1000,
        data,
        close,
        hold_ms: 15_000,
    };
    let mut out = Vec::new();
    request.encode(&mut out);
    assert_eq!(out.len(), request.encoded_len());
    let decoded = payload::decode_tunnel_request(&out).unwrap();
    assert_eq!(decoded.data, data);
    assert_eq!(decoded.seq, seq);
    out
}

#[test]
fn tunnel_requests_match_nox_core() {
    let _dit = ecc_field::dit::Guard::set();
    let hello = tape_bytes("hello", 517);
    assert_eq!(
        hex(&encode_tunnel(0, true, &hello, false)),
        get("payload.tunnel.open")
    );
    let write = tape_bytes("write", 90);
    assert_eq!(
        hex(&encode_tunnel(3, false, &write, false)),
        get("payload.tunnel.write")
    );
    assert_eq!(
        hex(&encode_tunnel(4, false, &[], true)),
        get("payload.tunnel.close")
    );
}

#[test]
fn tunnel_replies_match_nox_core() {
    let _dit = ecc_field::dit::Guard::set();
    let fins = [
        None,
        Some(Fin::Eof),
        Some(Fin::NeedSurbs),
        Some(Fin::Expired),
    ];
    for (at, fin) in fins.into_iter().enumerate() {
        let data = tape_bytes(&format!("reply {at}"), 300 + at);
        let reply = TunnelReply::Data {
            seq: 7,
            offset: 40_000 + at as u64,
            data: &data,
            fin,
        };
        let wire = unhex(get(&format!("payload.reply.data{at}")));
        assert_eq!(decode_tunnel_reply(&wire).unwrap(), reply);
        let mut out = Vec::new();
        encode_tunnel_reply(&reply, &mut out);
        assert_eq!(out, wire);
    }
    for (at, code) in RejectCode::ALL.iter().enumerate() {
        let reply = TunnelReply::Rejected {
            seq: u32::try_from(at).unwrap(),
            code: *code,
            retryable: code.retryable(),
            detail: format!("detail {at}"),
        };
        let wire = unhex(get(&format!("payload.reject{at}")));
        assert_eq!(
            decode_tunnel_reply(&wire).unwrap(),
            reply,
            "{}",
            code.name()
        );
        let mut out = Vec::new();
        encode_tunnel_reply(&reply, &mut out);
        assert_eq!(out, wire);
    }
}

#[test]
fn relayer_payloads_match_nox_core() {
    let _dit = ecc_field::dit::Guard::set();
    let wire = unhex(get("payload.service_response"));
    let (request_id, fragment) = decode_service_response(&wire).unwrap();
    assert_eq!(
        (
            request_id,
            fragment.message_id,
            fragment.total,
            fragment.sequence
        ),
        (5, 5, 1, 0)
    );
    assert!(fragment.fec.is_none());
    let mut out = Vec::new();
    payload::encode_service_response(5, 5, fragment.data, &mut out);
    assert_eq!(out, wire);
    let inner = decode_tunnel_reply(fragment.data).unwrap();
    assert_eq!(inner.seq(), 2);

    let wire = unhex(get("payload.service_response_fec"));
    let (request_id, fragment) = decode_service_response(&wire).unwrap();
    assert_eq!(request_id, 9);
    let fec = fragment.fec.unwrap();
    assert_eq!((fec.data_shards, fec.original_len), (2, 100));

    let data = tape_bytes("forward", 31_684);
    let mut out = Vec::new();
    payload::encode_forward_fragment(0xfeed_beef_0000_0001, 2, 1, &data, &mut out);
    assert_eq!(hex(&out), get("payload.forward_fragment"));
    assert!(out.len() <= anon_rpc_nox::sphinx::PAYLOAD_MAX);
}

#[test]
fn anonymous_request_matches_nox_core() {
    let _dit = ecc_field::dit::Guard::set();
    let route = Route::of_lists(&[5, 1], &[84, 82]);
    let mut tape = Tape::new("anon");
    let blocks: Vec<Surb> = (0..2)
        .map(|_| surb::new_v2(&route.hops(), 1, &mut tape).unwrap().0)
        .collect();
    let inner = encode_tunnel(0, true, &tape_bytes("hello", 517), false);
    let mut out = Vec::new();
    payload::encode_anonymous_request(&inner, &blocks, &mut out);
    let surbs_len: usize = blocks.iter().map(Surb::encoded_len).sum();
    assert_eq!(
        out.len(),
        payload::anonymous_request_len(inner.len(), surbs_len)
    );
    assert_eq!(hex(&out), get("payload.anonymous_request"));
    match payload::decode_padded_relayer(&out, payload::RELAYER_PADDED_MAX).unwrap() {
        payload::Relayer::AnonymousRequest {
            inner: got, count, ..
        } => {
            assert_eq!((got, count), (&inner[..], 2));
        }
        payload::Relayer::Fragment(_) => panic!("not a fragment"),
    }
}

impl Route {
    fn of_lists(nodes: &[usize], lens: &[usize]) -> Route {
        Route {
            nodes: nodes.to_vec(),
            keys: nodes
                .iter()
                .map(|n| x25519::x25519_base(&secret(*n)))
                .collect(),
            addresses: nodes
                .iter()
                .zip(lens)
                .map(|(n, len)| address(*n, *len))
                .collect(),
        }
    }
}

#[test]
fn claim_batch_matches_nox_node() {
    let _dit = ecc_field::dit::Guard::set();
    let ids = [
        "000102030405060708090a0b0c0d0e0f",
        "ffeeddccbbaa99887766554433221100",
        "0123456789abcdef0123456789abcdef",
    ];
    let data = [
        tape_bytes("claim 0", 32_296),
        tape_bytes("claim 1", 10),
        Vec::new(),
    ];
    let items: Vec<claim::Item<'_>> = ids
        .iter()
        .zip(&data)
        .enumerate()
        .map(|(at, (id, data))| claim::Item {
            reclaimed: at == 1,
            id: claim::decode_hex(id.as_bytes()).unwrap(),
            data,
        })
        .collect();
    let mut out = Vec::new();
    claim::write_batch(&items, &mut out);
    assert_eq!(sha(&out), get("claim.batch"));
    assert_eq!(out.len().to_string(), get("claim.batch.len"));
    let mut batch = claim::read_batch(&out).unwrap();
    for item in &items {
        assert_eq!(batch.next_item().unwrap().as_ref(), Some(item));
    }
    assert_eq!(batch.next_item().unwrap(), None);
}

#[test]
fn fingerprint_matches_nox_core() {
    let _dit = ecc_field::dit::Guard::set();
    let addresses: Vec<[u8; 20]> = get("fingerprint.addresses")
        .split(',')
        .map(|text| claim::decode_hex(&text.as_bytes()[2..]).unwrap())
        .collect();
    assert_eq!(
        hex(&fingerprint(addresses.iter())),
        get("fingerprint.value")
    );
}
