use websocket::header::{FrameHeader, HeaderRead, decode_header, encode_header};
use websocket::{
    Close, Connection, Event, FRAME_BYTES_MAX, HEADER_BYTES_MAX, HandshakeError, MESSAGE_BYTES_MAX,
    ReceiveError, RequestError, Scheme, SendError, State, Target, Upgrade, accept_for, key_for,
    open,
};

const RFC_NONCE: &[u8; 16] = b"the sample nonce";
const RFC_KEY: &[u8; 24] = b"dGhlIHNhbXBsZSBub25jZQ==";
const RFC_ACCEPT: &[u8; 28] = b"s3pPLMBiTxaQ9kYGzzhZRbK+xOo=";
const RFC_MASK: [u8; 4] = [0x37, 0xfa, 0x21, 0x3d];
const HELLO_MASKED: &[u8] = &[0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58];

fn target<'a>(scheme: Scheme, host: &'a str, port: u16, path: &'a str) -> Target<'a> {
    Target {
        scheme,
        host,
        port,
        path,
    }
}

fn request(target: &Target<'_>) -> Vec<u8> {
    let mut out = vec![0; websocket::REQUEST_BYTES_MAX];
    let (_, len) = open(target, RFC_NONCE, &mut out).unwrap();
    out.truncate(len);
    out
}

#[test]
fn rfc_key_and_accept() {
    assert_eq!(&key_for(RFC_NONCE), RFC_KEY);
    assert_eq!(&accept_for(RFC_KEY), RFC_ACCEPT);
}

#[test]
fn request_matches_tungstenite() {
    let cases: &[(Target<'_>, &str)] = &[
        (
            target(Scheme::Ws, "server.example.com", 80, "/chat"),
            "server.example.com",
        ),
        (
            target(Scheme::Wss, "server.example.com", 443, "/"),
            "server.example.com",
        ),
        (target(Scheme::Ws, "1.2.3.4", 9000, "/"), "1.2.3.4:9000"),
        (
            target(Scheme::Wss, "Gateway.Example", 9001, "/"),
            "gateway.example:9001",
        ),
        (
            target(Scheme::Ws, "[2001:db8::1]", 9000, "/"),
            "[2001:db8::1]:9000",
        ),
        (target(Scheme::Wss, "h", 80, "/a?b=c"), "h:80"),
        (target(Scheme::Ws, "h", 443, "/"), "h:443"),
        (target(Scheme::Ws, "h", 0, "/"), "h:0"),
        (target(Scheme::Ws, "h", 65535, "/"), "h:65535"),
    ];
    for (target, host) in cases {
        let expected = format!(
            "GET {} HTTP/1.1\r\nHost: {host}\r\nConnection: Upgrade\r\nUpgrade: websocket\r\n\
             Sec-WebSocket-Version: 13\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n\r\n",
            target.path
        );
        assert_eq!(String::from_utf8(request(target)).unwrap(), expected);
    }
}

#[test]
fn request_refusals() {
    let mut out = [0; websocket::REQUEST_BYTES_MAX];
    let long_host = "a".repeat(256);
    let long_path = format!("/{}", "a".repeat(2048));
    let refused: &[(Target<'_>, RequestError)] = &[
        (target(Scheme::Ws, "", 80, "/"), RequestError::Host),
        (target(Scheme::Ws, "a b", 80, "/"), RequestError::Host),
        (target(Scheme::Ws, "a\r\nX: y", 80, "/"), RequestError::Host),
        (target(Scheme::Ws, "a:80", 80, "/"), RequestError::Host),
        (target(Scheme::Ws, "[::1", 80, "/"), RequestError::Host),
        (target(Scheme::Ws, "[]", 80, "/"), RequestError::Host),
        (target(Scheme::Ws, "[g::1]", 80, "/"), RequestError::Host),
        (target(Scheme::Ws, &long_host, 80, "/"), RequestError::Host),
        (target(Scheme::Ws, "h", 80, ""), RequestError::Path),
        (target(Scheme::Ws, "h", 80, "chat"), RequestError::Path),
        (target(Scheme::Ws, "h", 80, "/a b"), RequestError::Path),
        (target(Scheme::Ws, "h", 80, "/\u{e9}"), RequestError::Path),
        (target(Scheme::Ws, "h", 80, &long_path), RequestError::Path),
    ];
    for (target, error) in refused {
        assert_eq!(
            open(target, RFC_NONCE, &mut out).unwrap_err(),
            *error,
            "{target:?}"
        );
    }
    let small = &mut [0; 40];
    assert_eq!(
        open(&target(Scheme::Ws, "h", 80, "/"), RFC_NONCE, small).unwrap_err(),
        RequestError::BufferTooSmall { needed: 140 }
    );
    let longest = "a".repeat(255);
    let path = format!("/{}", "a".repeat(2047));
    assert_eq!(
        open(
            &target(Scheme::Ws, &longest, 65535, &path),
            RFC_NONCE,
            &mut out
        )
        .unwrap()
        .1,
        websocket::REQUEST_BYTES_MAX
    );
}

const ACCEPTED: &[u8] = b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n";

fn respond(response: &[u8]) -> Result<Upgrade, HandshakeError> {
    let mut out = [0; websocket::REQUEST_BYTES_MAX];
    let (opening, _) = open(&target(Scheme::Ws, "h", 80, "/"), RFC_NONCE, &mut out).unwrap();
    opening.read_response(response)
}

fn opened(response: &[u8]) -> usize {
    match respond(response) {
        Ok(Upgrade::Open { head_len, .. }) => head_len,
        other => panic!("{other:?}"),
    }
}

#[test]
fn responses_accepted() {
    assert_eq!(opened(ACCEPTED), ACCEPTED.len());
    let mut with_frame = ACCEPTED.to_vec();
    with_frame.extend_from_slice(&[0x81, 0x00]);
    assert_eq!(opened(&with_frame), ACCEPTED.len());
    let variants: &[&[u8]] = &[
        b"HTTP/1.1 101 x\r\nupgrade: WebSocket\r\nconnection: keep-alive, upgrade\r\nsec-websocket-accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\nServer: x\r\n\r\n",
        b"HTTP/1.1 101 x\r\nUpgrade: websocket\r\nConnection: close\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n",
    ];
    for response in variants {
        assert_eq!(opened(response), response.len());
    }
    for cut in 0..ACCEPTED.len() {
        assert!(
            matches!(respond(&ACCEPTED[..cut]), Ok(Upgrade::Partial(_))),
            "{cut}"
        );
    }
}

#[test]
fn responses_refused() {
    let refused: &[(&[u8], HandshakeError)] = &[
        (b"HTTP/1.1 200 OK\r\n\r\n", HandshakeError::Status(200)),
        (b"HTTP/1.1 100 Continue\r\n\r\n", HandshakeError::Status(100)),
        (b"HTTP/1.0 101 x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n", HandshakeError::Version),
        (b"HTTP/1.1 101 x\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n", HandshakeError::Upgrade),
        (b"HTTP/1.1 101 x\r\nUpgrade: h2c\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n", HandshakeError::Upgrade),
        (b"HTTP/1.1 101 x\r\nUpgrade: websocket\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n", HandshakeError::Connection),
        (b"HTTP/1.1 101 x\r\nUpgrade: websocket\r\nConnection: Upgraded\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n", HandshakeError::Connection),
        (b"HTTP/1.1 101 x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n\r\n", HandshakeError::Accept),
        (b"HTTP/1.1 101 x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo\r\n\r\n", HandshakeError::Accept),
        (b"HTTP/1.1 101 x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n", HandshakeError::Accept),
        (b"HTTP/1.1 101 x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\nSec-WebSocket-Extensions: permessage-deflate\r\n\r\n", HandshakeError::Extension),
        (b"HTTP/1.1 101 x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\nSec-WebSocket-Protocol: chat\r\n\r\n", HandshakeError::Subprotocol),
        (b"HTTP/1.1 1o1 x\r\n\r\n", HandshakeError::Head(websocket::HeadError::Status)),
    ];
    for (response, error) in refused {
        assert_eq!(
            respond(response).unwrap_err(),
            *error,
            "{}",
            String::from_utf8_lossy(response)
        );
    }
}

fn events(connection: &mut Connection, mut input: &[u8]) -> Result<Vec<String>, ReceiveError> {
    let mut seen = Vec::new();
    while !input.is_empty() {
        let received = connection.receive(input)?;
        assert!(received.consumed > 0 || received.event.is_some());
        if let Some(event) = received.event {
            seen.push(format!("{event:?}"));
        }
        input = &input[received.consumed..];
    }
    Ok(seen)
}

#[test]
fn rfc_server_frames() {
    let cases: &[(&[u8], &[&str])] = &[
        (
            &[0x81, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f],
            &["Text(\"Hello\")"],
        ),
        (
            &[0x01, 0x03, 0x48, 0x65, 0x6c, 0x80, 0x02, 0x6c, 0x6f],
            &["Text(\"Hello\")"],
        ),
        (
            &[0x89, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f],
            &["Ping([72, 101, 108, 108, 111])"],
        ),
        (
            &[0x8a, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f],
            &["Pong([72, 101, 108, 108, 111])"],
        ),
        (
            &[0x01, 0x01, 0x48, 0x89, 0x00, 0x80, 0x01, 0x69],
            &["Ping([])", "Text(\"Hi\")"],
        ),
        (&[0x82, 0x00, 0x81, 0x00], &["Binary([])", "Text(\"\")"]),
        (&[0x88, 0x00], &["Close(None)"]),
        (
            &[0x88, 0x04, 0x03, 0xe8, 0x6f, 0x6b],
            &["Close(Some(Close { code: 1000, reason: \"ok\" }))"],
        ),
        (
            &[0x88, 0x02, 0x03, 0xec],
            &["Close(Some(Close { code: 1002, reason: \"Protocol violation\" }))"],
        ),
    ];
    for (input, expected) in cases {
        for split in 0..=input.len() {
            let mut connection = Connection::new();
            let mut seen = events(&mut connection, &input[..split]).unwrap();
            seen.extend(events(&mut connection, &input[split..]).unwrap());
            assert_eq!(seen, *expected, "{input:x?} split at {split}");
        }
    }
}

fn big(header: &[u8], len: usize) -> Vec<u8> {
    let mut frame = header.to_vec();
    frame.extend((0..len).map(|i| i.to_le_bytes()[0]));
    frame
}

#[test]
fn rfc_lengths() {
    for (header, len) in [
        (&[0x82, 0x7e, 0x01, 0x00][..], 256),
        (&[0x82, 0x7f, 0, 0, 0, 0, 0, 1, 0, 0][..], 65536),
        (&[0x82, 0x7d][..], 125),
        (&[0x82, 0x7e, 0x00, 0x7e][..], 126),
        (&[0x82, 0x7e, 0x00, 0x00][..], 0),
    ] {
        let frame = big(header, len);
        let mut connection = Connection::new();
        let received = connection.receive(&frame).unwrap();
        assert_eq!(received.consumed, frame.len());
        assert_eq!(received.event, Some(Event::Binary(&frame[header.len()..])));
    }
}

#[test]
fn rfc_client_frames() {
    let mut connection = Connection::new();
    let mut out = [0; 64];
    let len = connection.send_text("Hello", RFC_MASK, &mut out).unwrap();
    assert_eq!(&out[..len], &[&[0x81, 0x85][..], HELLO_MASKED].concat()[..]);
    connection
        .receive(&[0x89, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f])
        .unwrap();
    let len = connection
        .poll_transmit(RFC_MASK, &mut out)
        .unwrap()
        .unwrap();
    assert_eq!(&out[..len], &[&[0x8a, 0x85][..], HELLO_MASKED].concat()[..]);
    assert_eq!(connection.poll_transmit(RFC_MASK, &mut out), Ok(None));
    let mut buf = vec![0; HEADER_BYTES_MAX + 256];
    buf[HEADER_BYTES_MAX..]
        .iter_mut()
        .enumerate()
        .for_each(|(i, b)| *b = i.to_le_bytes()[0]);
    let range = connection
        .send_binary_in_place(&mut buf, 256, [0; 4])
        .unwrap();
    assert_eq!(range, HEADER_BYTES_MAX - 8..HEADER_BYTES_MAX + 256);
    assert_eq!(
        &buf[range.start..HEADER_BYTES_MAX],
        &[0x82, 0xfe, 0x01, 0x00, 0, 0, 0, 0]
    );
    let mut copy = vec![0; 300];
    let len = connection
        .send_binary(&buf[HEADER_BYTES_MAX..], [0; 4], &mut copy)
        .unwrap();
    assert_eq!(&copy[..len], &buf[range]);
    assert_eq!(
        connection.send_binary(&[0; 200], RFC_MASK, &mut out),
        Err(SendError::BufferTooSmall { needed: 208 })
    );
    assert_eq!(
        connection.ping(&[0; 126], RFC_MASK, &mut out),
        Err(SendError::ControlTooLarge)
    );
}

#[test]
fn closing_handshakes() {
    let mut out = [0; 64];
    let mut connection = Connection::new();
    let reason = Close {
        code: 1000,
        reason: "ok",
    };
    let len = connection.close(Some(reason), [0; 4], &mut out).unwrap();
    assert_eq!(
        &out[..len],
        &[0x88, 0x84, 0, 0, 0, 0, 0x03, 0xe8, 0x6f, 0x6b]
    );
    assert_eq!(connection.state(), State::CloseSent);
    assert_eq!(
        connection.send_binary(b"x", [0; 4], &mut out),
        Err(SendError::Closed)
    );
    assert_eq!(
        events(&mut connection, &[0x82, 0x01, 0x78, 0x89, 0x00])
            .unwrap()
            .len(),
        2
    );
    assert_eq!(connection.poll_transmit([0; 4], &mut out), Ok(None));
    events(&mut connection, &[0x88, 0x02, 0x03, 0xe8]).unwrap();
    assert_eq!(connection.state(), State::Closed);
    assert_eq!(
        connection.receive(&[0x81, 0x00]).unwrap_err(),
        ReceiveError::AfterClose
    );

    let mut connection = Connection::new();
    events(
        &mut connection,
        &[0x89, 0x01, 0x61, 0x88, 0x05, 0x0f, 0xa0, 0x62, 0x79, 0x65],
    )
    .unwrap();
    assert_eq!(connection.state(), State::CloseReceived);
    let len = connection.poll_transmit([0; 4], &mut out).unwrap().unwrap();
    assert_eq!(
        &out[..len],
        &[0x88, 0x85, 0, 0, 0, 0, 0x0f, 0xa0, 0x62, 0x79, 0x65]
    );
    assert_eq!(connection.state(), State::Closed);
    assert_eq!(connection.poll_transmit([0; 4], &mut out), Ok(None));

    let mut connection = Connection::new();
    events(&mut connection, &[0x88, 0x02, 0x03, 0xed]).unwrap();
    let len = connection.poll_transmit([0; 4], &mut out).unwrap().unwrap();
    assert_eq!(&out[6..len], b"\x03\xeaProtocol violation");
}

#[test]
fn close_refusals() {
    let mut out = [0; 64];
    let mut connection = Connection::new();
    assert_eq!(
        connection.close(
            Some(Close {
                code: 1005,
                reason: ""
            }),
            [0; 4],
            &mut out
        ),
        Err(SendError::CloseCode)
    );
    let long = "a".repeat(124);
    assert_eq!(
        connection.close(
            Some(Close {
                code: 1000,
                reason: &long
            }),
            [0; 4],
            &mut out
        ),
        Err(SendError::ControlTooLarge)
    );
}

#[test]
fn refused_frames() {
    let over_frame = (FRAME_BYTES_MAX as u64 + 1).to_be_bytes();
    let refused: &[(&[u8], ReceiveError)] = &[
        (&[0xc1, 0x00], ReceiveError::ReservedBits),
        (&[0xa1, 0x00], ReceiveError::ReservedBits),
        (&[0x91, 0x00], ReceiveError::ReservedBits),
        (&[0x83, 0x00], ReceiveError::ReservedOpcode),
        (&[0x87, 0x00], ReceiveError::ReservedOpcode),
        (&[0x8b, 0x00], ReceiveError::ReservedOpcode),
        (&[0x8f, 0x00], ReceiveError::ReservedOpcode),
        (&[0x81, 0x80, 1, 2, 3, 4], ReceiveError::MaskedFrame),
        (&[0x09, 0x00], ReceiveError::FragmentedControl),
        (&[0x89, 0x7e, 0x00, 0x7e], ReceiveError::ControlTooLarge),
        (&[0x80, 0x00], ReceiveError::UnexpectedContinuation),
        (
            &[0x01, 0x00, 0x81, 0x00],
            ReceiveError::ExpectedContinuation,
        ),
        (&[0x81, 0x01, 0xff], ReceiveError::InvalidUtf8),
        (&[0x01, 0x01, 0xc3, 0x80, 0x00], ReceiveError::InvalidUtf8),
        (&[0x88, 0x01, 0x03], ReceiveError::CloseLength),
        (&[0x88, 0x03, 0x03, 0xe8, 0xff], ReceiveError::InvalidUtf8),
        (&[0x88, 0x00, 0x81, 0x00], ReceiveError::AfterClose),
        (
            &[0x82, 0x7f, 0x80, 0, 0, 0, 0, 0, 0, 0],
            ReceiveError::FrameTooLarge,
        ),
        (
            &[
                0x82,
                0x7f,
                over_frame[0],
                over_frame[1],
                over_frame[2],
                over_frame[3],
                over_frame[4],
                over_frame[5],
                over_frame[6],
                over_frame[7],
            ],
            ReceiveError::FrameTooLarge,
        ),
    ];
    for (input, error) in refused {
        let mut connection = Connection::new();
        assert_eq!(
            events(&mut connection, input).unwrap_err(),
            *error,
            "{input:x?}"
        );
        assert_eq!(connection.state(), State::Failed);
        assert_eq!(
            connection.receive(&[0x81, 0x00]).unwrap_err(),
            ReceiveError::Failed
        );
        assert_eq!(
            connection.send_binary(b"x", [0; 4], &mut [0; 16]),
            Err(SendError::Closed)
        );
    }
    let mut connection = Connection::new();
    let half = (MESSAGE_BYTES_MAX / 2) as u64;
    let mut input = vec![0x02, 0x7f];
    input.extend_from_slice(&half.to_be_bytes());
    input.resize(input.len() + MESSAGE_BYTES_MAX / 2, 0);
    input.extend_from_slice(&[0x80, 0x7f]);
    input.extend_from_slice(&(half + 1).to_be_bytes());
    assert_eq!(
        events(&mut connection, &input).unwrap_err(),
        ReceiveError::MessageTooLarge
    );
}

#[test]
fn header_round_trips() {
    let lens = [
        0,
        1,
        125,
        126,
        127,
        65535,
        65536,
        u64::from(u32::MAX),
        u64::MAX,
    ];
    for fin in [false, true] {
        for opcode in 0..16 {
            for rsv in 0..8 {
                for mask in [None, Some([1, 2, 3, 4])] {
                    for payload_len in lens {
                        let header = FrameHeader {
                            fin,
                            rsv,
                            opcode,
                            mask,
                            payload_len,
                        };
                        let mut head = [0; HEADER_BYTES_MAX];
                        let header_len = encode_header(&header, &mut head);
                        assert_eq!(
                            decode_header(&head, HEADER_BYTES_MAX),
                            HeaderRead::Done { header, header_len }
                        );
                        assert_eq!(decode_header(&head, header_len - 1), HeaderRead::Partial);
                    }
                }
            }
        }
    }
}
