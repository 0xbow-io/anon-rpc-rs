use std::io::{self, Read, Write};

use tungstenite::protocol::frame::coding::{Data, OpCode};
use tungstenite::protocol::frame::{Frame, FrameHeader};
use tungstenite::protocol::{Role, WebSocket, WebSocketConfig};
use tungstenite::{Error, Message};
use websocket::{
    Connection, Event, FRAME_BYTES_MAX, HEADER_BYTES_MAX, MESSAGE_BYTES_MAX, ReceiveError, Scheme,
    Target,
};

pub const CLASSES: &[&str] = &[
    "receive: both end cleanly",
    "receive: both refuse",
    "receive: ours refuses a header early",
    "receive: messages",
    "encode: frames",
    "request: written",
    "request: both refuse",
    "request: ours writes what url or http refuses",
    "request: ours refuses a path outside RFC 3986",
];

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Counts {
    pub inputs: u64,
    pub reached: [u64; 9],
    pub digest: u64,
}

impl Counts {
    fn reach(&mut self, class: usize) {
        self.reached[class] += 1;
    }

    fn mix(&mut self, bytes: &[u8]) {
        self.digest = bytes
            .iter()
            .fold(self.digest ^ 0xcbf2_9ce4_8422_2325, |hash, byte| {
                (hash ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3)
            });
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Seen {
    Text(String),
    Binary(Vec<u8>),
    Ping(Vec<u8>),
    Pong(Vec<u8>),
    Close(Option<(u16, String)>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum End {
    Clean,
    Refused,
    Header,
    Utf8,
}

struct Pipe {
    input: Vec<u8>,
    at: usize,
    read_bytes_max: usize,
    written: Vec<u8>,
}

impl Read for Pipe {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let left = &self.input[self.at..];
        let take = left.len().min(buf.len()).min(self.read_bytes_max);
        buf[..take].copy_from_slice(&left[..take]);
        self.at += take;
        Ok(take)
    }
}

impl Write for Pipe {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.written.extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub fn client_frames(mut bytes: &[u8]) -> Vec<(u8, Vec<u8>)> {
    let mut frames = Vec::new();
    // Bound: each frame consumes at least its 6-byte masked header.
    while bytes.len() >= 6 {
        let second = bytes[1];
        assert!(second & 0x80 != 0, "a client frame is masked");
        let (len, ext) = match second & 0x7f {
            126 => (usize::from(u16::from_be_bytes([bytes[2], bytes[3]])), 2),
            127 => (
                u64::from_be_bytes(bytes[2..10].try_into().unwrap()) as usize,
                8,
            ),
            len => (usize::from(len), 0),
        };
        let key = [
            bytes[2 + ext],
            bytes[3 + ext],
            bytes[4 + ext],
            bytes[5 + ext],
        ];
        let payload = &bytes[6 + ext..6 + ext + len];
        frames.push((
            bytes[0],
            payload
                .iter()
                .enumerate()
                .map(|(i, b)| b ^ key[i % 4])
                .collect(),
        ));
        bytes = &bytes[6 + ext + len..];
    }
    assert!(bytes.is_empty(), "client frames end on a frame boundary");
    frames
}

fn theirs(input: &[u8], read_bytes_max: usize) -> (Vec<Seen>, End, Vec<u8>) {
    let pipe = Pipe {
        input: input.to_vec(),
        at: 0,
        read_bytes_max,
        written: Vec::new(),
    };
    let config = WebSocketConfig::default()
        .max_frame_size(Some(FRAME_BYTES_MAX))
        .max_message_size(Some(MESSAGE_BYTES_MAX));
    let mut socket = WebSocket::from_raw_socket(pipe, Role::Client, Some(config));
    let mut seen = Vec::new();
    // Bound: each message consumes at least a 2-byte header.
    let end = loop {
        match socket.read() {
            Ok(Message::Text(text)) => seen.push(Seen::Text(text.as_str().to_owned())),
            Ok(Message::Binary(bytes)) => seen.push(Seen::Binary(bytes.to_vec())),
            Ok(Message::Ping(bytes)) => seen.push(Seen::Ping(bytes.to_vec())),
            Ok(Message::Pong(bytes)) => seen.push(Seen::Pong(bytes.to_vec())),
            Ok(Message::Close(close)) => {
                seen.push(Seen::Close(close.map(|frame| {
                    (u16::from(frame.code), frame.reason.as_str().to_owned())
                })));
            }
            Ok(Message::Frame(_)) => unreachable!("a read never yields a raw frame"),
            Err(Error::ConnectionClosed | Error::AlreadyClosed) => break End::Clean,
            Err(Error::Protocol(
                tungstenite::error::ProtocolError::ResetWithoutClosingHandshake,
            )) => {
                break End::Clean;
            }
            Err(Error::Utf8(_)) => break End::Utf8,
            Err(_) => break End::Refused,
        }
    };
    let written = socket.get_ref().written.clone();
    (seen, end, written)
}

pub fn header_class(error: ReceiveError) -> bool {
    matches!(
        error,
        ReceiveError::ReservedBits
            | ReceiveError::ReservedOpcode
            | ReceiveError::MaskedFrame
            | ReceiveError::FragmentedControl
            | ReceiveError::ControlTooLarge
            | ReceiveError::FrameTooLarge
            | ReceiveError::MessageTooLarge
            | ReceiveError::UnexpectedContinuation
            | ReceiveError::ExpectedContinuation
            | ReceiveError::AfterClose
            | ReceiveError::InvalidUtf8
    )
}

fn seen_of(event: Event<'_>) -> Seen {
    match event {
        Event::Text(text) => Seen::Text(text.to_owned()),
        Event::Binary(bytes) => Seen::Binary(bytes.to_vec()),
        Event::Ping(bytes) => Seen::Ping(bytes.to_vec()),
        Event::Pong(bytes) => Seen::Pong(bytes.to_vec()),
        Event::Close(close) => Seen::Close(close.map(|c| (c.code, c.reason.to_owned()))),
    }
}

#[cfg(feature = "sim")]
fn arm(connection: &mut Connection, canary: Option<&str>) {
    if let Some(name) = canary {
        assert!(websocket::sim::arm(connection, name), "a known canary");
    }
}

#[cfg(not(feature = "sim"))]
fn arm(_: &mut Connection, canary: Option<&str>) {
    assert!(canary.is_none(), "canaries need the sim feature");
}

pub fn ours(
    input: &[u8],
    chunk_bytes_max: usize,
    canary: Option<&str>,
) -> (Vec<Seen>, Result<(), ReceiveError>, Vec<u8>) {
    let mut connection = Connection::new();
    arm(&mut connection, canary);
    let mut seen = Vec::new();
    let mut written = Vec::new();
    let mut out = [0; 256];
    for chunk in input.chunks(chunk_bytes_max) {
        let mut rest = chunk;
        // Bound: each receive consumes a byte or yields an event.
        while !rest.is_empty() {
            let received = match connection.receive(rest) {
                Ok(received) => received,
                Err(error) => return (seen, Err(error), written),
            };
            if let Some(event) = received.event {
                seen.push(seen_of(event));
            }
            rest = &rest[received.consumed..];
            if let Some(len) = connection
                .poll_transmit([0x5a, 0xa5, 0x0f, 0xf0], &mut out)
                .unwrap()
            {
                written.extend_from_slice(&out[..len]);
            }
        }
    }
    (seen, Ok(()), written)
}

pub fn agree(
    input: &[u8],
    selector: u8,
    canary: Option<&str>,
    counts: &mut Counts,
) -> Result<(), String> {
    let chunk = 1 + usize::from(selector % 32);
    let (seen, outcome, written) = ours(input, chunk, canary);
    let (their_seen, their_end, their_written) = theirs(input, 1 + usize::from(selector / 32));
    if seen != their_seen {
        return Err(format!(
            "messages differ: ours {seen:?}, theirs {their_seen:?}"
        ));
    }
    let class = match (outcome, their_end) {
        (Ok(()), End::Clean) => 0,
        (Err(_), End::Refused | End::Utf8) => 1,
        (Err(error), End::Clean) if header_class(error) => 2,
        (outcome, end) => return Err(format!("ours ended {outcome:?}, theirs {end:?}")),
    };
    counts.reach(class);
    if !seen.is_empty() {
        counts.reach(3);
    }
    let frames = client_frames(&written);
    let their_frames = client_frames(&their_written);
    if frames != their_frames {
        return Err(format!(
            "replies differ: ours {frames:?}, theirs {their_frames:?}"
        ));
    }
    counts.mix(format!("{seen:?}{outcome:?}").as_bytes());
    counts.mix(&written);
    Ok(())
}

pub fn check_encode(data: &[u8], canary: Option<&str>, counts: &mut Counts) {
    let Some((mask, payload)) = data.split_first_chunk::<4>() else {
        return;
    };
    let mut connection = Connection::new();
    arm(&mut connection, canary);
    let mut ours = vec![0; websocket::frame_len(payload.len())];
    let written = connection.send_binary(payload, *mask, &mut ours).unwrap();
    assert_eq!(written, ours.len());
    let header = FrameHeader {
        is_final: true,
        opcode: OpCode::Data(Data::Binary),
        mask: Some(*mask),
        ..FrameHeader::default()
    };
    let mut theirs = Vec::new();
    Frame::from_payload(header.clone(), bytes::Bytes::copy_from_slice(payload))
        .format(&mut theirs)
        .unwrap();
    assert_eq!(ours, theirs, "the binary frames differ");
    let mut buf = vec![0; HEADER_BYTES_MAX + payload.len()];
    buf[HEADER_BYTES_MAX..].copy_from_slice(payload);
    let range = connection
        .send_binary_in_place(&mut buf, payload.len(), *mask)
        .unwrap();
    assert_eq!(&buf[range], &theirs[..], "the in-place frame differs");
    if let Ok(text) = std::str::from_utf8(payload) {
        let written = connection.send_text(text, *mask, &mut ours).unwrap();
        let header = FrameHeader {
            opcode: OpCode::Data(Data::Text),
            ..header
        };
        let mut theirs = Vec::new();
        Frame::from_payload(header, bytes::Bytes::copy_from_slice(payload))
            .format(&mut theirs)
            .unwrap();
        assert_eq!(&ours[..written], &theirs[..], "the text frames differ");
    }
    counts.reach(4);
    counts.mix(&ours);
}

fn rfc3986_path(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || b"-._~!$&'()*+,;=:@/?%".contains(&byte)
}

const HOST_ALPHABET: &[u8] = b"aZ09-._~[]:%x";

fn theirs_request(
    scheme: Scheme,
    host: &str,
    port: u16,
    path: &str,
    nonce: &[u8; 16],
) -> Option<Vec<u8>> {
    let name = if scheme == Scheme::Ws { "ws" } else { "wss" };
    let endpoint = url::Url::parse(&format!("{name}://{host}:{port}"))
        .ok()
        .filter(|endpoint| {
            endpoint
                .host_str()
                .is_some_and(|parsed| parsed.eq_ignore_ascii_case(host))
        });
    endpoint.and_then(|endpoint| {
        let uri = format!("{}{}", endpoint.as_str().trim_end_matches('/'), path);
        let mut request =
            tungstenite::client::IntoClientRequest::into_client_request(uri.as_str()).ok()?;
        let key = websocket::key_for(nonce);
        request.headers_mut().insert(
            "Sec-WebSocket-Key",
            std::str::from_utf8(&key).ok()?.parse().ok()?,
        );
        let (bytes, _) = tungstenite::handshake::client::generate_request(request).ok()?;
        Some(bytes)
    })
}

fn check_request(data: &[u8], counts: &mut Counts) {
    let [flags, port_high, port_low, rest @ ..] = data else {
        return;
    };
    let scheme = if flags & 1 == 0 {
        Scheme::Ws
    } else {
        Scheme::Wss
    };
    let split = rest.len().min(usize::from(flags >> 1) % 40);
    let host: String = rest[..split]
        .iter()
        .map(|b| char::from(HOST_ALPHABET[usize::from(*b) % HOST_ALPHABET.len()]))
        .collect();
    let path: String = rest[split..]
        .iter()
        .map(|b| char::from(b'!' + b % 94))
        .filter(|c| *c != '#')
        .collect();
    let path = format!("/{path}");
    let port = u16::from_be_bytes([*port_high, *port_low]);
    let nonce = [7; 16];
    let target = Target {
        scheme,
        host: &host,
        port,
        path: &path,
    };
    let mut out = vec![0; websocket::REQUEST_BYTES_MAX];
    let ours = websocket::open(&target, &nonce, &mut out).map(|(_, len)| out[..len].to_vec());
    let theirs = theirs_request(scheme, &host, port, &path, &nonce);
    match (ours, theirs) {
        (Ok(ours), Some(theirs)) => {
            assert_eq!(
                String::from_utf8_lossy(&ours),
                String::from_utf8_lossy(&theirs),
                "{target:?}"
            );
            counts.reach(5);
            counts.mix(&ours);
        }
        (Err(_), None) => counts.reach(6),
        (Err(websocket::RequestError::Path), Some(_)) if !path.bytes().all(rfc3986_path) => {
            counts.reach(8);
        }
        (Ok(ours), None) => {
            if std::env::var_os("WEBSOCKET_FUZZ_SHOW").is_some() {
                println!("{target:?}");
            }
            counts.reach(7);
            counts.mix(&ours);
        }
        (Err(error), Some(theirs)) => panic!(
            "ours refused {target:?} with {error:?}, theirs wrote {}",
            String::from_utf8_lossy(&theirs)
        ),
    }
}

pub fn check(data: &[u8], counts: &mut Counts) {
    counts.inputs += 1;
    let Some((&mode, rest)) = data.split_first() else {
        return;
    };
    match mode {
        0..=191 => {
            let Some((&selector, stream)) = rest.split_first() else {
                return;
            };
            if let Err(error) = agree(stream, selector, None, counts) {
                panic!("{error} on selector {selector} and stream {stream:02x?}");
            }
        }
        192..=223 => check_encode(rest, None, counts),
        _ => check_request(rest, counts),
    }
}
