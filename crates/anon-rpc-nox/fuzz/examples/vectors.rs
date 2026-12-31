use std::fmt::Write as _;

use nox_core::models::payloads::{
    encode_payload, RelayerPayload, ServiceRequest, TunnelFinV1, TunnelOpenV1, TunnelRejectCodeV1,
    TunnelReplyV1, TunnelRequestV1,
};
use nox_core::protocol::fec::FecInfo;
use nox_core::protocol::fragmentation::Fragment;
use nox_crypto::sphinx::lioness::{lioness_encrypt, LionessKeys};
use nox_crypto::sphinx::surb::Surb;
use nox_crypto::sphinx::{
    build_multi_hop_packet_with_rng, into_result, zero_fill, PathHop, ProcessResult, SphinxHeader,
};
use rand::{CryptoRng, RngCore};
use sha2::{Digest, Sha256};
use x25519_dalek::{PublicKey, StaticSecret};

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

impl RngCore for Tape {
    fn next_u32(&mut self) -> u32 {
        let mut b = [0u8; 4];
        self.fill_bytes(&mut b);
        u32::from_le_bytes(b)
    }
    fn next_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.fill_bytes(&mut b);
        u64::from_le_bytes(b)
    }
    fn fill_bytes(&mut self, dest: &mut [u8]) {
        for byte in dest {
            if self.used == 32 {
                let mut h = Sha256::new();
                h.update(&self.label);
                h.update(self.counter.to_be_bytes());
                self.block = h.finalize().into();
                self.counter += 1;
                self.used = 0;
            }
            *byte = self.block[self.used];
            self.used += 1;
        }
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rand::Error> {
        self.fill_bytes(dest);
        Ok(())
    }
}

impl CryptoRng for Tape {}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::new();
    for b in bytes {
        write!(out, "{b:02x}").unwrap();
    }
    out
}

fn sha(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

fn emit(name: &str, value: &str) {
    println!("{name} {value}");
}

fn tape_bytes(label: &str, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    Tape::new(label).fill_bytes(&mut out);
    out
}

fn secret(index: usize) -> StaticSecret {
    let bytes: [u8; 32] = tape_bytes(&format!("node {index}"), 32).try_into().unwrap();
    StaticSecret::from(bytes)
}

fn address(index: usize, len: usize) -> String {
    let base = format!("/ip4/203.0.113.{index}/tcp/9000/p2p/12D3KooW");
    let mut out = base;
    let alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let fill = tape_bytes(&format!("address {index}"), len);
    for b in fill {
        if out.len() >= len {
            break;
        }
        out.push(alphabet[usize::from(b) % alphabet.len()] as char);
    }
    out.truncate(len);
    out
}

fn path(nodes: &[usize], lens: &[usize]) -> Vec<PathHop> {
    nodes
        .iter()
        .zip(lens)
        .map(|(&n, &len)| PathHop {
            public_key: PublicKey::from(&secret(n)),
            address: address(n, len),
        })
        .collect()
}

fn emit_path(name: &str, nodes: &[usize], lens: &[usize]) {
    let list: Vec<String> = nodes.iter().map(ToString::to_string).collect();
    emit(&format!("{name}.nodes"), &list.join(","));
    let lens: Vec<String> = lens.iter().map(ToString::to_string).collect();
    emit(&format!("{name}.address_lens"), &lens.join(","));
}

fn peel(name: &str, nodes: &[usize], mut packet: Vec<u8>) -> Vec<u8> {
    for (hop, &n) in nodes.iter().enumerate() {
        let (header, body) = SphinxHeader::from_bytes(&packet).unwrap();
        let verified = header.verify(&secret(n)).unwrap();
        let delivery = verified.delivery_id();
        let v2 = verified.reply_v2_flag();
        match into_result(verified.process(body.to_vec()).unwrap()) {
            ProcessResult::Forward {
                next_hop,
                next_packet,
                processed_body,
            } => {
                emit(&format!("{name}.hop{hop}.next"), &hex(next_hop.as_bytes()));
                emit(&format!("{name}.hop{hop}.v2"), &v2.to_string());
                let next = next_packet.to_bytes(&processed_body);
                emit(&format!("{name}.hop{hop}.header"), &hex(&next[..472]));
                emit(&format!("{name}.hop{hop}.body"), &sha(&next[472..]));
                packet = next;
            }
            ProcessResult::Exit { payload } => {
                emit(&format!("{name}.final.v2"), &v2.to_string());
                emit(&format!("{name}.final.delivery"), &hex(&delivery));
                emit(&format!("{name}.final.body"), &sha(&payload));
                return payload;
            }
        }
    }
    panic!("{name}: no hop delivered");
}

fn forward(name: &str, nodes: &[usize], lens: &[usize], payload_len: usize, zero: bool) {
    emit_path(name, nodes, lens);
    let payload = tape_bytes(&format!("{name} payload"), payload_len);
    emit(&format!("{name}.payload_len"), &payload_len.to_string());
    emit(&format!("{name}.zero"), &zero.to_string());
    let mut rng = Tape::new(name);
    let route = path(nodes, lens);
    let packet = if zero {
        zero_fill::build_multi_hop_packet_with_rng(&route, &payload, 1, &mut rng).unwrap()
    } else {
        build_multi_hop_packet_with_rng(&route, &payload, 1, &mut rng).unwrap()
    };
    emit(&format!("{name}.packet.header"), &hex(&packet[..472]));
    emit(&format!("{name}.packet.body"), &sha(&packet[472..]));
    let delivered = peel(name, nodes, packet);
    assert_eq!(&delivered[..payload_len], &payload[..]);
}

fn surb(name: &str, nodes: &[usize], lens: &[usize], message_len: usize) {
    emit_path(name, nodes, lens);
    emit(&format!("{name}.message_len"), &message_len.to_string());
    let mut rng = Tape::new(name);
    let (surb, recovery) = Surb::new_v2_with_rng(&path(nodes, lens), 1, &mut rng).unwrap();
    emit(
        &format!("{name}.surb"),
        &hex(&bincode::serialize(&surb).unwrap()),
    );
    emit(&format!("{name}.recovery.id"), &hex(&recovery.id));
    let message = tape_bytes(&format!("{name} message"), message_len);
    let packet = surb.encapsulate_v2(&message).unwrap().into_bytes();
    emit(&format!("{name}.sealed.header"), &hex(&packet[..472]));
    emit(&format!("{name}.sealed.body"), &sha(&packet[472..]));
    let body = peel(name, nodes, packet);
    assert_eq!(recovery.decrypt(&body).unwrap(), message);
}

fn lioness(name: &str, len: usize) {
    let pi: [u8; 32] = tape_bytes(&format!("{name} pi"), 32).try_into().unwrap();
    let mut data = tape_bytes(&format!("{name} data"), len);
    lioness_encrypt(&LionessKeys::from_pi(&pi), &mut data);
    emit(&format!("{name}.len"), &len.to_string());
    emit(&format!("{name}.out"), &sha(&data));
}

fn payload<T: serde::Serialize>(name: &str, value: &T) {
    emit(name, &hex(&encode_payload(value).unwrap()));
}

fn tunnel(seq: u32, open: bool, data: &[u8], close: bool) -> ServiceRequest {
    ServiceRequest::TunnelV1(TunnelRequestV1 {
        tunnel_id: tape_bytes("tunnel id", 16).try_into().unwrap(),
        seq,
        open: open.then(|| TunnelOpenV1 {
            host: "arb-sepolia.example.org".into(),
            port: 443,
        }),
        ack_offset: u64::from(seq) * 1000,
        data: data.to_vec(),
        close,
        hold_ms: 15_000,
    })
}

fn payloads() {
    payload(
        "payload.tunnel.open",
        &tunnel(0, true, &tape_bytes("hello", 517), false),
    );
    payload(
        "payload.tunnel.write",
        &tunnel(3, false, &tape_bytes("write", 90), false),
    );
    payload("payload.tunnel.close", &tunnel(4, false, &[], true));
    let fins = [
        None,
        Some(TunnelFinV1::Eof),
        Some(TunnelFinV1::NeedSurbs),
        Some(TunnelFinV1::Expired),
    ];
    for (at, fin) in fins.into_iter().enumerate() {
        let reply = TunnelReplyV1::Data {
            seq: 7,
            offset: 40_000 + at as u64,
            data: tape_bytes(&format!("reply {at}"), 300 + at),
            fin,
        };
        payload(&format!("payload.reply.data{at}"), &reply);
    }
    let codes = [
        TunnelRejectCodeV1::Malformed,
        TunnelRejectCodeV1::Disabled,
        TunnelRejectCodeV1::PortNotAllowed,
        TunnelRejectCodeV1::HostNotAllowed,
        TunnelRejectCodeV1::NotTls,
        TunnelRejectCodeV1::DestinationBlocked,
        TunnelRejectCodeV1::DnsFailed,
        TunnelRejectCodeV1::ConnectFailed,
        TunnelRejectCodeV1::SessionLimit,
        TunnelRejectCodeV1::RateLimited,
        TunnelRejectCodeV1::UnknownSession,
        TunnelRejectCodeV1::OutOfOrder,
        TunnelRejectCodeV1::ByteLimit,
        TunnelRejectCodeV1::UpstreamClosed,
        TunnelRejectCodeV1::Expired,
    ];
    for (at, code) in codes.into_iter().enumerate() {
        let reply = TunnelReplyV1::Rejected {
            seq: at as u32,
            code,
            retryable: code.retryable(),
            detail: format!("detail {at}"),
        };
        payload(&format!("payload.reject{at}"), &reply);
    }
    let inner = encode_payload(&TunnelReplyV1::Data {
        seq: 2,
        offset: 9,
        data: tape_bytes("inner", 1200),
        fin: Some(TunnelFinV1::Eof),
    })
    .unwrap();
    let fragment = Fragment {
        message_id: 5,
        total_fragments: 1,
        sequence: 0,
        data: inner,
        fec: None,
    };
    payload(
        "payload.service_response",
        &RelayerPayload::ServiceResponse {
            request_id: 5,
            fragment,
        },
    );
    let fec = Fragment {
        message_id: 0x0102_0304_0506_0708,
        total_fragments: 3,
        sequence: 1,
        data: tape_bytes("fec", 64),
        fec: Some(FecInfo {
            data_shard_count: 2,
            original_data_len: 100,
        }),
    };
    payload(
        "payload.service_response_fec",
        &RelayerPayload::ServiceResponse {
            request_id: 9,
            fragment: fec,
        },
    );
    let forward = Fragment {
        message_id: 0xfeed_beef_0000_0001,
        total_fragments: 2,
        sequence: 1,
        data: tape_bytes("forward", 31_684),
        fec: None,
    };
    payload(
        "payload.forward_fragment",
        &RelayerPayload::Fragment { frag: forward },
    );
}

fn anonymous_request() {
    let name = "anon";
    let mut rng = Tape::new(name);
    let back = path(&[5, 1], &[84, 82]);
    let mut surbs = Vec::new();
    for _ in 0..2 {
        surbs.push(Surb::new_v2_with_rng(&back, 1, &mut rng).unwrap().0);
    }
    let inner = encode_payload(&tunnel(0, true, &tape_bytes("hello", 517), false)).unwrap();
    payload(
        "payload.anonymous_request",
        &RelayerPayload::AnonymousRequest {
            inner,
            reply_surbs: surbs,
        },
    );
}

fn claim_batch() {
    let items: [(bool, &str, Vec<u8>); 3] = [
        (
            false,
            "reply-0-000102030405060708090a0b0c0d0e0f",
            tape_bytes("claim 0", 32_296),
        ),
        (
            true,
            "reply-0-ffeeddccbbaa99887766554433221100",
            tape_bytes("claim 1", 10),
        ),
        (
            false,
            "reply-0-0123456789abcdef0123456789abcdef",
            Vec::new(),
        ),
    ];
    let mut out = vec![1u8];
    out.extend_from_slice(&(items.len() as u16).to_be_bytes());
    for (reclaimed, id, data) in &items {
        out.push(u8::from(*reclaimed));
        out.extend_from_slice(&(id.len() as u16).to_be_bytes());
        out.extend_from_slice(id.as_bytes());
        out.extend_from_slice(&(data.len() as u32).to_be_bytes());
        out.extend_from_slice(data);
    }
    emit("claim.batch", &sha(&out));
    emit("claim.batch.len", &out.len().to_string());
}

fn fingerprint() {
    let addresses: Vec<String> = (0..10)
        .map(|n| format!("0x{}", hex(&tape_bytes(&format!("member {n}"), 20))))
        .collect();
    emit("fingerprint.addresses", &addresses.join(","));
    emit(
        "fingerprint.value",
        &hex(&nox_core::compute_topology_fingerprint(&addresses)),
    );
}

fn main() {
    for len in [33, 100, 4096, 32_296] {
        lioness(&format!("lioness{len}"), len);
    }
    forward("fwd1", &[1], &[82], 31_716, false);
    forward("fwd2", &[1, 2], &[82, 85], 10, false);
    forward("fwd3", &[1, 2, 3], &[82, 85, 81], 1_000, false);
    forward("fwd3zero", &[1, 2, 3], &[82, 85, 81], 1_000, true);
    forward("fwd4", &[1, 2, 3, 4], &[94, 94, 94, 94], 0, false);
    surb("surb2", &[5, 1], &[84, 82], 1_234);
    surb("surb3", &[5, 2, 1], &[93, 93, 40], 32_279);
    surb("surb1", &[1], &[82], 0);
    payloads();
    anonymous_request();
    claim_batch();
    fingerprint();
}
