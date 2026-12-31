use std::net::{Ipv4Addr, Ipv6Addr};
use std::pin::Pin;
use std::task::{Context, Poll};

use anon_rpc_nym::exit::{self, Addresses, Connect, FrameKind, Incoming, Version};
use anon_rpc_nym::gateway::{FRAME_LEN_MAX, GatewayError, Greeted, Identity, PACKET_AT, Pushed};
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::wire::Writer;
use futures::channel::mpsc;
use futures::{Sink, Stream, StreamExt};
use nym_crypto::asymmetric::ed25519;
use nym_gateway_requests::registration::handshake::gateway_handshake;
use nym_gateway_requests::{
    BandwidthResponse, BinaryResponse, ClientControlRequest, SendResponse, ServerResponse,
};
use nym_ip_packet_requests::codec::MultiIpPacketCodec;
use nym_ip_packet_requests::v8::request::{ControlRequest, IpPacketRequest, IpPacketRequestData};
use nym_ip_packet_requests::v8::response as v8;
use nym_ip_packet_requests::v10::response as v10;
use nym_ip_packet_requests::{IpPair, v9};
use nym_lp_data::packet::frame::{
    LpFrame, LpFrameKind, SphinxStreamFrameAttributes, SphinxStreamMsgType,
};
use nym_sphinx::receiver::ReconstructedMessage;
use nym_task::ShutdownToken;
use tungstenite::Message;

type Item = Result<Message, tungstenite::Error>;

struct Socket {
    from_client: mpsc::UnboundedReceiver<Item>,
    to_client: mpsc::UnboundedSender<Message>,
}

impl Stream for Socket {
    type Item = Item;
    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Item>> {
        self.from_client.poll_next_unpin(cx)
    }
}

impl Sink<Message> for Socket {
    type Error = mpsc::SendError;
    fn poll_ready(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {
        self.to_client.poll_ready(cx)
    }
    fn start_send(mut self: Pin<&mut Self>, item: Message) -> Result<(), Self::Error> {
        self.to_client.start_send(item)
    }
    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {
        Poll::Ready(Ok(()))
    }
    fn poll_close(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {
        Poll::Ready(Ok(()))
    }
}

fn server(response: ServerResponse) -> String {
    let Message::Text(text) = Message::from(response) else {
        panic!("responses are text");
    };
    text.to_string()
}

async fn text(from: &mut mpsc::UnboundedReceiver<Message>) -> String {
    match from.next().await {
        Some(Message::Text(text)) => text.to_string(),
        other => panic!("expected text, got {other:?}"),
    }
}

async fn handshake(seed: u8, wrong_gateway: bool) {
    let mut rng = Drbg::new(&[seed; 32]);
    let mut official = rand::rng();
    let keys = ed25519::KeyPair::new(&mut official);
    let expected = if wrong_gateway {
        *ed25519::KeyPair::new(&mut official).public_key()
    } else {
        *keys.public_key()
    };
    let identity = Identity::new(&mut rng);
    let greeted = Greeted::new(expected.to_bytes());
    let hello: ClientControlRequest = anon_rpc_nym::gateway::SUPPORTED_PROTOCOL
        .to_owned()
        .try_into()
        .unwrap();
    assert!(matches!(hello, ClientControlRequest::SupportedProtocol {}));
    let answer = server(ServerResponse::SupportedProtocol { version: 7 });
    let (offered, init) = greeted.read(&answer, &identity, &mut rng).unwrap();
    let ClientControlRequest::RegisterHandshakeInitRequest {
        protocol_version,
        data,
    } = init.try_into().unwrap()
    else {
        panic!("the gateway reads a handshake request");
    };
    assert_eq!(protocol_version, 6);
    let (to_gateway, from_client) = mpsc::unbounded();
    let (to_client, mut from_gateway) = mpsc::unbounded();
    let gateway = tokio::spawn(async move {
        let mut official = rand::make_rng::<rand::rngs::StdRng>();
        let mut socket = Socket {
            from_client,
            to_client,
        };
        let token = ShutdownToken::new();
        gateway_handshake(
            &mut official,
            &mut socket,
            &keys,
            data,
            protocol_version,
            token,
        )
        .await
    });
    let material = text(&mut from_gateway).await;
    let proved = offered.read(&material, &identity, &mut rng);
    if wrong_gateway {
        assert_eq!(proved.err(), Some(GatewayError::Identity));
        gateway.abort();
        return;
    }
    let (proved, material) = proved.unwrap();
    to_gateway
        .unbounded_send(Ok(Message::Text(material.into())))
        .unwrap();
    let accepted = proved.read(&text(&mut from_gateway).await).unwrap();
    let result = gateway.await.unwrap().unwrap();
    let registered = server(ServerResponse::Register {
        protocol_version: 6,
        status: true,
        upgrade_mode: false,
    });
    let (claiming, claim) = accepted.read(&registered).unwrap();
    let claim: ClientControlRequest = claim.to_owned().try_into().unwrap();
    assert!(matches!(
        claim,
        ClientControlRequest::ClaimFreeTestnetBandwidth
    ));
    let bandwidth = server(ServerResponse::Bandwidth(BandwidthResponse {
        available_total: 1 << 36,
        upgrade_mode: false,
    }));
    let mut session = claiming.read(&bandwidth).unwrap();
    session
        .on_text(&server(ServerResponse::Send(SendResponse {
            remaining_bandwidth: 77,
            upgrade_mode: false,
        })))
        .unwrap();
    assert_eq!(session.bandwidth(), 77);
    let key = result.derived_key;
    for len in [21usize, 1643] {
        let message = vec![len as u8; len];
        let pushed = BinaryResponse::PushedMixMessage {
            message: message.clone(),
        };
        let mut frame = pushed.into_encrypted_tagged_bytes(&key).unwrap();
        match session.open(&mut frame).unwrap() {
            Pushed::Ack(ack) => assert_eq!(ack.to_vec(), message),
            Pushed::Message(body) => assert_eq!(body.to_vec(), message),
        }
    }
    let mut frame = [0u8; FRAME_LEN_MAX];
    let packet: Vec<u8> = (0..=255).cycle().take(2422).collect();
    frame[PACKET_AT..PACKET_AT + packet.len()].copy_from_slice(&packet);
    let sealed = session.seal(&mut rng, &mut frame, packet.len()).unwrap();
    assert_eq!(sealed[..2], [2, 1]);
    let nonce = nym_gateway_requests::SharedSymmetricKey::validate_aead_nonce(&sealed[2..14]);
    assert_eq!(key.decrypt(&sealed[14..], &nonce.unwrap()).unwrap(), packet);
}

fn frame(stream: u64, content: Vec<u8>) -> Vec<u8> {
    let attributes = SphinxStreamFrameAttributes {
        stream_id: stream,
        msg_type: SphinxStreamMsgType::Data,
        sequence_num: 5,
    };
    let mut bytes = bytes::BytesMut::new();
    LpFrame::new_stream(attributes, content).encode(&mut bytes);
    bytes.to_vec()
}

fn unframe(bytes: &[u8]) -> (SphinxStreamFrameAttributes, Vec<u8>) {
    let frame = LpFrame::decode(bytes).unwrap();
    assert_eq!(frame.kind(), LpFrameKind::SphinxStream);
    let attributes = SphinxStreamFrameAttributes::parse(&frame.header.frame_attributes).unwrap();
    (attributes, frame.content.to_vec())
}

fn requests(rng: &mut Drbg) {
    let stream = rng.u64();
    let mut open = [0u8; exit::HEADER_LEN];
    exit::put_header(&mut Writer::new(&mut open), stream, FrameKind::Open, 0);
    let (attributes, content) = unframe(&open);
    assert_eq!((attributes.stream_id, content.len()), (stream, 0));
    assert_eq!(attributes.msg_type, SphinxStreamMsgType::Open);
    for round in 0..2000u32 {
        let request = rng.u64() >> rng.below(64);
        let unix_seconds = rng.below(8_000_000_000);
        let nanos = u32::try_from(rng.below(1_000_000_000)).unwrap();
        let version = if round % 2 == 0 {
            Version::V9
        } else {
            Version::V10
        };
        let mut out = [0u8; exit::CONNECT_LEN_MAX];
        let mut writer = Writer::new(&mut out);
        let connect = Connect {
            stream,
            request,
            version,
            unix_seconds,
            nanos,
        };
        exit::put_connect(&mut writer, &connect);
        let len = exit::CONNECT_LEN_MAX - writer.left();
        let (_, content) = unframe(&out[..len]);
        let message = ReconstructedMessage {
            message: content.clone(),
            sender_tag: None,
        };
        let parsed = IpPacketRequest::from_reconstructed_message(&message).unwrap();
        assert_eq!(parsed.protocol.version, if round % 2 == 0 { 9 } else { 10 });
        assert_eq!(parsed.to_bytes().unwrap(), content);
        let IpPacketRequestData::Control(control) = parsed.data else {
            panic!("a connect request is control");
        };
        let ControlRequest::Connect(connect) = *control else {
            panic!("the exit reads a connect request");
        };
        assert_eq!(connect.request_id, request);
        assert_eq!(
            connect.timestamp.unix_timestamp(),
            unix_seconds.cast_signed()
        );
        assert_eq!(connect.timestamp.nanosecond(), nanos);
    }
    for len in [0usize, 20, 40, 248, 249, 250, 1280, 1420, 1500] {
        let packet = vec![0x45; len];
        let mut out = vec![0u8; exit::data_len(len)];
        let mut writer = Writer::new(&mut out);
        exit::put_data(&mut writer, stream, 9, &packet);
        assert_eq!(writer.left(), 0);
        let (attributes, content) = unframe(&out);
        assert_eq!(attributes.sequence_num, 9);
        let official = v9::new_data_request(MultiIpPacketCodec::bundle_one_packet(packet.into()));
        assert_eq!(official.to_bytes().unwrap(), content);
    }
}

fn responses(rng: &mut Drbg) {
    let stream = rng.u64();
    let ips = IpPair {
        ipv4: Ipv4Addr::new(10, 0, 3, 7),
        ipv6: Ipv6Addr::new(0xfc00, 0, 0, 0, 0, 0, 3, 7),
    };
    let request_id = rng.u64();
    let connected = |mtu| Incoming::Connected {
        request: request_id,
        addresses: Addresses {
            v4: ips.ipv4,
            v6: ips.ipv6,
            mtu,
        },
    };
    let new = v10::IpPacketResponse {
        version: 10,
        data: v10::IpPacketResponseData::Control(Box::new(v10::ControlResponse::Connect(
            v10::ConnectResponse {
                request_id,
                reply: v10::ConnectResponseReply::Success(v10::ConnectSuccess { ips, mtu: 1410 }),
            },
        ))),
    };
    let bytes = frame(stream, new.to_bytes().unwrap());
    assert_eq!(exit::parse(&bytes, stream), Ok(connected(1410)));
    assert!(exit::parse(&bytes, stream ^ 1).is_err());
    let old = |reply| v8::IpPacketResponse {
        version: 9,
        data: v8::IpPacketResponseData::Control(Box::new(reply)),
    };
    let check = |reply, expected: Incoming<'_>| {
        let bytes = frame(stream, old(reply).to_bytes().unwrap());
        assert_eq!(exit::parse(&bytes, stream), Ok(expected));
    };
    let connect = |reply| v8::ControlResponse::Connect(v8::ConnectResponse { request_id, reply });
    check(
        connect(v8::ConnectResponseReply::Success(v8::ConnectSuccess {
            ips,
        })),
        connected(exit::MTU_FALLBACK),
    );
    check(
        connect(v8::ConnectResponseReply::Failure(
            v8::ConnectFailureReason::NoAvailableIp,
        )),
        Incoming::Refused {
            request: request_id,
        },
    );
    check(
        v8::ControlResponse::UnrequestedDisconnect(v8::UnrequestedDisconnect {
            reason: v8::UnrequestedDisconnectReason::ClientMixnetTrafficTimeout,
        }),
        Incoming::Disconnected,
    );
    check(
        v8::ControlResponse::Pong(v8::PongResponse { request_id }),
        Incoming::Other,
    );
    check(
        v8::ControlResponse::Info(v8::InfoResponse {
            request_id: 0,
            reply: v8::InfoResponseReply::ExitPolicyFilterCheckFailed {
                dst: "192.0.2.1:25".to_owned(),
            },
            level: v8::InfoLevel::Warn,
        }),
        Incoming::PolicyRefused("192.0.2.1:25"),
    );
    let mut bundle = Vec::new();
    for len in [60usize, 1, 1200] {
        bundle.extend_from_slice(&MultiIpPacketCodec::bundle_one_packet(vec![7; len].into()));
    }
    let bytes = frame(
        stream,
        v9::new_ip_packet_response(bundle.into())
            .to_bytes()
            .unwrap(),
    );
    let Ok(Incoming::Packets(packets)) = exit::parse(&bytes, stream) else {
        panic!("the client reads bundled packets");
    };
    let lengths: Vec<_> = exit::packets(packets).map(<[u8]>::len).collect();
    assert_eq!(lengths, [60, 1, 1200]);
}

#[tokio::main(flavor = "current_thread")]
async fn main() {
    let _dit = ecc_field::dit::Guard::set();
    for seed in 0..32 {
        handshake(seed, false).await;
        handshake(seed, true).await;
        let mut rng = Drbg::new(&[seed; 32]);
        requests(&mut rng);
        responses(&mut rng);
    }
    println!("64 handshakes, 64000 connect requests and every response kind agree");
}
