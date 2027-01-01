use std::net::SocketAddr;
use std::sync::Arc;

use anon_rpc_nym::address::{Recipient, node_address};
use anon_rpc_nym::gateway::Identity;
use anon_rpc_nym::mix::{Cover, Delivered, Mix, Sends, Setup};
use anon_rpc_nym::packet::FORWARD_LEN_MAX;
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::route::{Gateway, Topology};
use anon_rpc_nym::sphinx::Hop;
use nym_crypto::asymmetric::{ed25519, x25519};
use nym_crypto::symmetric::stream_cipher;
use nym_sphinx::addressing::clients::Recipient as OfficialRecipient;
use nym_sphinx::addressing::nodes::NymNodeRoutingAddress;
use nym_sphinx::anonymous_replies::ReplySurbWithKeyRotation;
use nym_sphinx::anonymous_replies::requests::{RepliableMessageContent, ReplyMessage};
use nym_sphinx::forwarding::packet::MixPacket;
use nym_sphinx::message::NymMessage;
use nym_sphinx::params::{PacketSize, PacketType, ReplySurbEncryptionAlgorithm, SphinxKeyRotation};
use nym_sphinx::receiver::{MessageReceiver, SphinxMessageReceiver};
use nym_sphinx::{NymPacket, NymProcessedPacket, ProcessedPacketData};

const ACK_LEN: usize = 405;
const PLAINTEXT_LEN: usize = 2048;
const CONTENT_LEN: usize = 1611;
const NODES: usize = 10;

struct Node {
    address: SocketAddr,
    private: [u8; 32],
    public: [u8; 32],
}

struct Network {
    nodes: Vec<Node>,
}

struct Arrived {
    destination: [u8; 32],
    plaintext: Vec<u8>,
    delay_nanos: u64,
    node: usize,
}

impl Network {
    fn new(rng: &mut Drbg) -> Self {
        let nodes = (0..NODES).map(|index| {
            let private = rng.array::<32>();
            let port = 1789 + u16::try_from(index).unwrap();
            let address = if index % 3 == 2 {
                SocketAddr::from(([0x2001, 0xdb8, 0, 0, 0, 0, 0, port], port))
            } else {
                SocketAddr::from(([10, 0, 0, u8::try_from(index).unwrap()], port))
            };
            Node {
                address,
                private,
                public: *x25519::PublicKey::from(
                    &x25519::PrivateKey::from_bytes(&private).unwrap(),
                )
                .as_bytes(),
            }
        });
        Self {
            nodes: nodes.collect(),
        }
    }

    fn hop(&self, index: usize) -> Hop {
        let node = &self.nodes[index];
        Hop {
            address: node_address(node.address),
            key: node.public,
        }
    }

    fn walk(&self, mut next: NymNodeRoutingAddress, mut packet: NymPacket) -> Arrived {
        let mut delay_nanos = 0;
        let mut hops = 0;
        loop {
            hops += 1;
            let mut nodes = self.nodes.iter();
            let node = nodes.position(|node| NymNodeRoutingAddress::from(node.address) == next);
            let node = node.expect("the packet names a node of the network");
            let key = x25519::PrivateKey::from_bytes(&self.nodes[node].private).unwrap();
            let NymProcessedPacket::Sphinx(processed) =
                packet.process(key.as_ref()).expect("the node accepts it")
            else {
                panic!("only Sphinx packets are sent");
            };
            match processed.data {
                ProcessedPacketData::ForwardHop {
                    next_hop_packet,
                    next_hop_address,
                    delay,
                } => {
                    delay_nanos += delay.to_nanos();
                    next = next_hop_address.try_into().unwrap();
                    packet = NymPacket::Sphinx(next_hop_packet);
                }
                ProcessedPacketData::FinalHop {
                    destination,
                    identifier,
                    payload,
                } => {
                    assert_eq!(hops, 4);
                    assert_eq!(identifier, [0; 16]);
                    return Arrived {
                        destination: destination.as_bytes(),
                        plaintext: payload.recover_plaintext().unwrap(),
                        delay_nanos,
                        node,
                    };
                }
            }
        }
    }
}

struct World {
    network: Network,
    mix: Mix,
    client: Identity,
    exit: Recipient,
    exit_private: x25519::PrivateKey,
    receiver: SphinxMessageReceiver,
    now: u64,
    home: usize,
    exit_node: usize,
}

const IDLE_PACKETS: usize = 64;

struct Tally {
    messages: usize,
    covers: usize,
    loops: usize,
    replies: usize,
    delays: Vec<u64>,
}

fn world(seed: u8) -> World {
    let mut rng = Drbg::new(&[seed; 32]);
    let network = Network::new(&mut rng);
    let client = Identity::new(&mut rng);
    let gateway = |index: usize, rng: &mut Drbg| Gateway {
        identity: Identity::new(rng).public,
        hop: network.hop(index),
        entry: None,
    };
    let gateways = vec![gateway(8, &mut rng), gateway(9, &mut rng)];
    let exit_private = x25519::PrivateKey::from_bytes(&rng.array::<32>()).unwrap();
    let exit = Recipient {
        identity: Identity::new(&mut rng).public,
        encryption: *x25519::PublicKey::from(&exit_private).as_bytes(),
        gateway: gateways[1].identity,
    };
    let topology = Arc::new(Topology {
        rotation: 540 + u32::from(seed % 2),
        layers: [
            vec![network.hop(0), network.hop(1), network.hop(2)],
            vec![network.hop(3), network.hop(4)],
            vec![network.hop(5), network.hop(6), network.hop(7)],
        ],
        gateways,
        exits: Vec::new(),
    });
    let mut mix = Mix::new(
        Drbg::new(&rng.array()),
        Setup {
            identity: client.public,
            gateway: topology.gateways[0].identity,
            topology,
            cover: Cover::Full,
            now: 0,
        },
    );
    mix.set_exit(exit);
    World {
        network,
        mix,
        client,
        exit,
        exit_private,
        receiver: SphinxMessageReceiver::new(),
        now: 0,
        home: 8,
        exit_node: 9,
    }
}

impl World {
    fn next(&mut self) -> (Vec<u8>, Arrived) {
        loop {
            self.now = self.now.max(self.mix.next_deadline());
            let mut out = [0u8; FORWARD_LEN_MAX];
            let Some(len) = self.mix.poll_packet(self.now, &mut out).unwrap() else {
                continue;
            };
            let packet = MixPacket::try_from_v2_bytes(&out[..len]).unwrap();
            let expected = self.mix.topology().rotation().byte();
            assert_eq!(packet.key_rotation() as u8, expected);
            assert_eq!(packet.packet_type(), PacketType::Mix);
            let next = packet.next_hop();
            let arrived = self.network.walk(next, packet.into_packet());
            assert_eq!(arrived.plaintext.len(), PLAINTEXT_LEN);
            return (out[..len].to_vec(), arrived);
        }
    }

    fn acknowledge(&mut self, ack: &[u8]) {
        let first = NymNodeRoutingAddress::try_from_bytes(&ack[..19]).unwrap();
        let packet = NymPacket::sphinx_from_bytes(&ack[19..]).unwrap();
        let arrived = self.network.walk(first, packet);
        assert_eq!(arrived.node, self.home);
        assert_eq!(arrived.destination, self.client.public);
        let content = arrived.plaintext.as_slice().try_into().unwrap();
        self.mix.on_ack(content, self.now);
    }

    fn reply(&mut self, surb: ReplySurbWithKeyRotation, fragment: &[u8]) -> Delivered {
        let key = surb.encryption_key().clone();
        let mut plaintext = vec![0xaa; ACK_LEN];
        plaintext.extend_from_slice(&key.compute_digest());
        let iv = stream_cipher::zero_iv::<ReplySurbEncryptionAlgorithm>();
        let sealed =
            stream_cipher::encrypt::<ReplySurbEncryptionAlgorithm>(key.inner(), &iv, fragment);
        plaintext.extend_from_slice(&sealed);
        let applied = surb
            .apply_surb(plaintext, PacketSize::RegularPacket, PacketType::Mix)
            .unwrap();
        let rotation = applied.key_rotation();
        let expected = self.mix.topology().rotation().byte();
        assert_eq!(rotation as u8, expected);
        assert_ne!(rotation, SphinxKeyRotation::Unknown);
        let first = applied.first_hop_address();
        let arrived = self.network.walk(first, applied.into_packet());
        assert_eq!(arrived.node, self.home);
        assert_eq!(arrived.destination, self.client.public);
        let delivered = arrived.plaintext[ACK_LEN..].try_into().unwrap();
        self.mix.on_message(delivered, self.now).unwrap()
    }
}

fn round(world: &mut World, rng: &mut Drbg, len: usize, tally: &mut Tally, dump: &mut Vec<u8>) {
    let mut sent = vec![0u8; len];
    rng.fill(&mut sent);
    let bytes = sent.clone();
    world
        .mix
        .send(2, Sends::Twice, len, move |writer| writer.put(&bytes))
        .unwrap();
    let mut surbs = loop {
        let (raw, arrived) = world.next();
        dump.extend_from_slice(&raw);
        tally.delays.push(arrived.delay_nanos);
        let (ack, delivered) = arrived.plaintext.split_at(ACK_LEN);
        if arrived.node == world.home && arrived.destination == world.client.public {
            let before = world.mix.counters().loops_returned;
            let delivered = delivered.try_into().unwrap();
            world.mix.on_message(delivered, world.now).unwrap();
            assert_eq!(world.mix.counters().loops_returned, before + 1);
            world.acknowledge(ack);
            tally.loops += 1;
            continue;
        }
        if arrived.destination == [0; 32] {
            world.acknowledge(ack);
            tally.covers += 1;
            continue;
        }
        assert_eq!(arrived.node, world.exit_node);
        assert_eq!(arrived.destination, world.exit.identity);
        world.acknowledge(ack);
        let mut delivered = delivered.to_vec();
        let receiver = &mut world.receiver;
        let fragment = receiver
            .recover_plaintext_from_regular_packet(&world.exit_private, &mut delivered)
            .unwrap();
        let fragment = receiver.recover_fragment(fragment).unwrap();
        let Some((message, _)) = receiver.insert_new_fragment(fragment).unwrap() else {
            continue;
        };
        let NymMessage::Repliable(message) = message else {
            panic!("the exit reads a repliable message");
        };
        let RepliableMessageContent::DataV2(data) = message.content else {
            panic!("the message carries data");
        };
        assert_eq!(data.message, sent);
        assert!(data.reply_surbs.len() >= 2);
        break data.reply_surbs;
    };
    tally.messages += 1;
    let answer = sent.iter().rev().take(1500).copied().collect::<Vec<_>>();
    let message = NymMessage::new_reply(ReplyMessage::new_data_message(answer.clone()));
    let padded = message.pad_to_full_packet_lengths(CONTENT_LEN);
    let mut official = rand::rng();
    let fragments = padded.split_into_fragments(&mut official, CONTENT_LEN);
    let mut last = Delivered::Nothing;
    for fragment in fragments {
        last = world.reply(surbs.pop().unwrap(), &fragment.into_bytes());
    }
    assert_eq!(last, Delivered::Reply(answer));
    tally.replies += 1;
    if let Some(surb) = surbs.pop() {
        ask_for_blocks(world, surb, rng);
    }
}

fn idle(world: &mut World, tally: &mut Tally) {
    for _ in 0..IDLE_PACKETS {
        let (_, arrived) = world.next();
        let (ack, delivered) = arrived.plaintext.split_at(ACK_LEN);
        world.acknowledge(ack);
        if arrived.destination == [0; 32] {
            assert!([world.home, world.exit_node].contains(&arrived.node));
            tally.covers += 1;
        } else if arrived.destination == world.client.public {
            let delivered = delivered.try_into().unwrap();
            world.mix.on_message(delivered, world.now).unwrap();
            tally.loops += 1;
        } else {
            assert_eq!(arrived.destination, world.exit.identity);
        }
    }
}

fn ask_for_blocks(world: &mut World, surb: ReplySurbWithKeyRotation, rng: &mut Drbg) {
    let exit = OfficialRecipient::new(
        ed25519::PublicKey::from_bytes(&world.exit.identity).unwrap(),
        x25519::PublicKey::from_bytes(&world.exit.encryption).unwrap(),
        ed25519::PublicKey::from_bytes(&world.exit.gateway).unwrap(),
    );
    assert_eq!(Recipient::parse(&exit.to_string()), Ok(world.exit));
    let wanted = u32::try_from(rng.below(9)).unwrap() + 1;
    let request = NymMessage::new_additional_surbs_request(exit, wanted);
    let padded = request.pad_to_full_packet_lengths(CONTENT_LEN);
    let mut official = rand::rng();
    let mut fragments = padded.split_into_fragments(&mut official, CONTENT_LEN);
    let fragment = fragments.pop().unwrap().into_bytes();
    assert_eq!(world.reply(surb, &fragment), Delivered::Nothing);
    let mut got = 0;
    while got < wanted as usize {
        let (_, arrived) = world.next();
        let (ack, delivered) = arrived.plaintext.split_at(ACK_LEN);
        world.acknowledge(ack);
        if arrived.destination != world.exit.identity {
            continue;
        }
        let mut delivered = delivered.to_vec();
        let receiver = &mut world.receiver;
        let fragment = receiver
            .recover_plaintext_from_regular_packet(&world.exit_private, &mut delivered)
            .unwrap();
        let fragment = receiver.recover_fragment(fragment).unwrap();
        let (message, _) = receiver.insert_new_fragment(fragment).unwrap().unwrap();
        let NymMessage::Repliable(message) = message else {
            panic!("the exit reads a repliable message");
        };
        let RepliableMessageContent::AdditionalSurbsV2(more) = message.content else {
            panic!("the message carries reply blocks");
        };
        got += more.reply_surbs.len();
    }
    assert_eq!(got, wanted as usize);
}

fn main() {
    let _dit = ecc_field::dit::Guard::set();
    let mut tally = Tally {
        messages: 0,
        covers: 0,
        loops: 0,
        replies: 0,
        delays: Vec::new(),
    };
    println!("# Packets that nym {} accepts.", env!("NYM_COMMIT"));
    println!("# Each line: seed, then the BLAKE3 digest of every packet the seed sent.");
    for seed in 0..8u8 {
        let mut world = world(seed);
        let mut rng = Drbg::new(&[seed ^ 0xff; 32]);
        let mut dump = Vec::new();
        for len in [0, 1, 600, 661, 662, 1500, 1604, 4000, 20_000] {
            round(&mut world, &mut rng, len, &mut tally, &mut dump);
        }
        idle(&mut world, &mut tally);
        println!("packets {seed} {}", hex::encode(blake3::hash(&dump)));
    }
    let mean = tally.delays.iter().sum::<u64>() / tally.delays.len() as u64;
    eprintln!(
        "{} messages, {} replies, {} covers, {} loops, mean travel {mean} ns",
        tally.messages, tally.replies, tally.covers, tally.loops
    );
    assert!(tally.covers > 0, "an idle client sends cover");
    assert!(
        (40_000_000..50_000_000).contains(&mean),
        "three hops of 15 ms"
    );
}
