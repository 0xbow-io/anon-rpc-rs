use std::collections::BTreeSet;

use websocket::{
    Close, Connection, Event, FRAME_BYTES_MAX, HEADER_BYTES_MAX, HandshakeError, ReceiveError,
    Scheme, State, Target, Upgrade, open, sim,
};

const SEEDS: u64 = 400;
const SEEDS_DIGEST: u64 = 0xd850_7071_4f6f_6789;
const MESSAGES_MAX: usize = 24;
const FRAGMENTS_MAX: usize = 5;
const CHUNK_BYTES_MAX: usize = 3000;
const SENDS_MAX: usize = 6;
const RECEIVES_MAX: usize = 1 << 16;

struct Rng(std::cell::Cell<u64>);

impl Rng {
    fn next(&self) -> u64 {
        self.0.set(self.0.get().wrapping_add(0x9e37_79b9_7f4a_7c15));
        let mut z = self.0.get();
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&self, bound: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(bound).unwrap()).unwrap()
    }

    fn chance(&self, one_in: usize) -> bool {
        self.below(one_in) == 0
    }

    fn bytes(&self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.next().to_le_bytes()[0]).collect()
    }

    fn mask(&self) -> [u8; 4] {
        let bytes = self.next().to_le_bytes();
        [bytes[0], bytes[1], bytes[2], bytes[3]]
    }

    fn text(&self, chars: usize) -> String {
        const PIECES: &[&str] = &[
            "a",
            "Z",
            "0",
            " ",
            "{",
            "\u{e9}",
            "\u{20ac}",
            "\u{1f600}",
            "\u{7ff}",
        ];
        (0..self.below(chars + 1))
            .map(|_| PIECES[self.below(PIECES.len())])
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Seen {
    Text(String),
    Binary(Vec<u8>),
    Ping(Vec<u8>),
    Pong(Vec<u8>),
    Close(Option<(u16, String)>),
}

impl Seen {
    fn of(event: Event<'_>) -> Self {
        match event {
            Event::Text(text) => Self::Text(text.to_owned()),
            Event::Binary(bytes) => Self::Binary(bytes.to_vec()),
            Event::Ping(bytes) => Self::Ping(bytes.to_vec()),
            Event::Pong(bytes) => Self::Pong(bytes.to_vec()),
            Event::Close(close) => Self::Close(close.map(|c| (c.code, c.reason.to_owned()))),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Fault {
    Rsv,
    Masked,
    Opcode,
    BadText,
    Oversize,
    FragmentedPing,
    LongPing,
    CloseOneByte,
    LoneContinuation,
}

const FAULTS: &[(Fault, ReceiveError)] = &[
    (Fault::Rsv, ReceiveError::ReservedBits),
    (Fault::Masked, ReceiveError::MaskedFrame),
    (Fault::Opcode, ReceiveError::ReservedOpcode),
    (Fault::BadText, ReceiveError::InvalidUtf8),
    (Fault::Oversize, ReceiveError::FrameTooLarge),
    (Fault::FragmentedPing, ReceiveError::FragmentedControl),
    (Fault::LongPing, ReceiveError::ControlTooLarge),
    (Fault::CloseOneByte, ReceiveError::CloseLength),
    (
        Fault::LoneContinuation,
        ReceiveError::UnexpectedContinuation,
    ),
];

fn frame(rng: &mut Rng, first: u8, payload: &[u8]) -> Vec<u8> {
    let len = payload.len();
    let mut out = vec![first];
    if len <= 125 && !rng.chance(16) {
        out.push(u8::try_from(len).unwrap());
    } else if len <= 0xffff && !rng.chance(16) {
        out.push(126);
        out.extend_from_slice(&u16::try_from(len).unwrap().to_be_bytes());
    } else {
        out.push(127);
        out.extend_from_slice(&u64::try_from(len).unwrap().to_be_bytes());
    }
    out.extend_from_slice(payload);
    out
}

struct Script {
    wire: Vec<u8>,
    expected: Vec<Seen>,
    pongs: Vec<Vec<u8>>,
    error: Option<ReceiveError>,
    server_closes: bool,
    close_reply: Option<Vec<u8>>,
}

fn control(rng: &mut Rng, script: &mut Script) {
    let payload = rng.bytes(rng.below(126));
    if rng.chance(2) {
        script.wire.extend(frame(rng, 0x89, &payload));
        script.pongs.push(payload.clone());
        script.expected.push(Seen::Ping(payload));
    } else {
        script.wire.extend(frame(rng, 0x8a, &payload));
        script.expected.push(Seen::Pong(payload));
    }
}

fn message(rng: &mut Rng, script: &mut Script) {
    let text = rng.chance(2);
    let payload = if text {
        rng.text(if rng.chance(8) { 4000 } else { 300 })
            .into_bytes()
    } else {
        let len = if rng.chance(16) {
            70_000
        } else {
            rng.below(3000)
        };
        rng.bytes(len)
    };
    let fragments = 1 + rng.below(FRAGMENTS_MAX);
    let mut cuts: Vec<usize> = (1..fragments)
        .map(|_| rng.below(payload.len() + 1))
        .collect();
    cuts.sort_unstable();
    cuts.push(payload.len());
    let mut start = 0;
    for (at, end) in cuts.iter().enumerate() {
        let opcode = if at > 0 {
            0
        } else if text {
            1
        } else {
            2
        };
        let fin = if at + 1 == cuts.len() { 0x80 } else { 0 };
        script
            .wire
            .extend(frame(rng, fin | opcode, &payload[start..*end]));
        start = *end;
        if fin == 0 && rng.chance(3) {
            control(rng, script);
        }
    }
    script.expected.push(if text {
        Seen::Text(String::from_utf8(payload).unwrap())
    } else {
        Seen::Binary(payload)
    });
}

fn faulty(rng: &mut Rng, fault: Fault) -> Vec<u8> {
    match fault {
        Fault::Rsv => frame(rng, 0x82 | (0x10 << rng.below(3)), b"x"),
        Fault::Masked => {
            let mut out = vec![0x82, 0x81];
            out.extend_from_slice(&rng.mask());
            out.push(0x78);
            out
        }
        Fault::Opcode => {
            let codes = [3, 4, 5, 6, 7, 11, 12, 13, 14, 15];
            frame(rng, 0x80 | codes[rng.below(codes.len())], b"")
        }
        Fault::BadText => {
            let bad: [&[u8]; 4] = [b"\xff", b"\xc3", b"\xed\xa0\x80", b"a\xf4\x90\x80\x80"];
            frame(rng, 0x81, bad[rng.below(4)])
        }
        Fault::Oversize => {
            let mut out = vec![0x82, 127];
            out.extend_from_slice(
                &u64::try_from(FRAME_BYTES_MAX + 1 + rng.below(1 << 40))
                    .unwrap()
                    .to_be_bytes(),
            );
            out
        }
        Fault::FragmentedPing => frame(rng, 0x09, b"p"),
        Fault::LongPing => frame(rng, 0x89, &[0; 126]),
        Fault::CloseOneByte => frame(rng, 0x88, b"\x03"),
        Fault::LoneContinuation => frame(rng, 0x80, b"c"),
    }
}

fn close_payload(rng: &mut Rng) -> (Vec<u8>, Option<(u16, String)>, Vec<u8>) {
    if rng.chance(5) {
        return (Vec::new(), None, Vec::new());
    }
    let reason = rng.text(20);
    let reason = if reason.len() > 123 {
        String::new()
    } else {
        reason
    };
    let codes: [u16; 14] = [
        1000, 1001, 1002, 1003, 1007, 1011, 1013, 3000, 4999, 1005, 999, 1004, 2000, 5000,
    ];
    let code = codes[rng.below(codes.len())];
    let mut payload = code.to_be_bytes().to_vec();
    payload.extend_from_slice(reason.as_bytes());
    if websocket::close_code_is_valid(code) {
        (payload.clone(), Some((code, reason)), payload)
    } else {
        let mut reply = 1002u16.to_be_bytes().to_vec();
        reply.extend_from_slice(b"Protocol violation");
        (
            payload,
            Some((1002, "Protocol violation".to_owned())),
            reply,
        )
    }
}

fn script(rng: &mut Rng) -> Script {
    let mut script = Script {
        wire: Vec::new(),
        expected: Vec::new(),
        pongs: Vec::new(),
        error: None,
        server_closes: rng.chance(2),
        close_reply: None,
    };
    let fault = rng.chance(3).then(|| FAULTS[rng.below(FAULTS.len())]);
    let messages = 1 + rng.below(MESSAGES_MAX);
    let fault_at = rng.below(messages);
    for at in 0..messages {
        if let Some((fault, error)) = fault.filter(|_| at == fault_at) {
            script.wire.extend(faulty(rng, fault));
            script.error = Some(error);
            return script;
        }
        if rng.chance(4) {
            control(rng, &mut script);
        } else {
            message(rng, &mut script);
        }
    }
    if script.server_closes {
        let (payload, seen, reply) = close_payload(rng);
        script.wire.extend(frame(rng, 0x88, &payload));
        script.expected.push(Seen::Close(seen));
        script.close_reply = Some(reply);
    }
    script
}

struct ModelServer {
    received: Vec<u8>,
    messages: Vec<(u8, Vec<u8>)>,
}

impl ModelServer {
    fn decode(&mut self) -> Result<(), String> {
        let mut at = 0;
        let bytes = &self.received;
        while at < bytes.len() {
            let first = bytes[at];
            let second = bytes[at + 1];
            if first & 0x70 != 0 || first & 0x80 == 0 || second & 0x80 == 0 {
                return Err(format!("client frame head {first:#x} {second:#x}"));
            }
            let (len, ext) = match second & 0x7f {
                126 => (
                    usize::from(u16::from_be_bytes([bytes[at + 2], bytes[at + 3]])),
                    2,
                ),
                127 => (
                    usize::try_from(u64::from_be_bytes(
                        bytes[at + 2..at + 10].try_into().unwrap(),
                    ))
                    .unwrap(),
                    8,
                ),
                len => (usize::from(len), 0),
            };
            let minimal = match ext {
                0 => true,
                2 => len > 125,
                _ => len > 0xffff,
            };
            if !minimal {
                return Err("a client length is not minimal".to_owned());
            }
            let key = &bytes[at + 2 + ext..at + 6 + ext];
            let start = at + 6 + ext;
            let payload = bytes[start..start + len]
                .iter()
                .enumerate()
                .map(|(i, b)| b ^ key[i % 4])
                .collect();
            self.messages.push((first & 0x0f, payload));
            at = start + len;
        }
        Ok(())
    }
}

fn handshake(rng: &mut Rng, log: &mut Vec<u8>) -> Result<Option<(Connection, Vec<u8>)>, String> {
    let nonce: [u8; 16] = rng.bytes(16).try_into().unwrap();
    let scheme = if rng.chance(2) {
        Scheme::Ws
    } else {
        Scheme::Wss
    };
    let port = [80, 443, 9000, 9001][rng.below(4)];
    let target = Target {
        scheme,
        host: "Gateway.Example",
        port,
        path: "/",
    };
    let mut request = [0; websocket::REQUEST_BYTES_MAX];
    let (mut opening, len) = open(&target, &nonce, &mut request).map_err(|e| format!("{e}"))?;
    let request = &request[..len];
    log.extend_from_slice(request);
    let text = std::str::from_utf8(request).unwrap();
    let key = text
        .split("Sec-WebSocket-Key: ")
        .nth(1)
        .unwrap()
        .get(..24)
        .unwrap();
    let (response, head, error) = respond(rng, key);
    let mut buffered = Vec::new();
    for piece in response.chunks(1 + rng.below(40)) {
        buffered.extend_from_slice(piece);
        match opening.read_response(&buffered) {
            Ok(Upgrade::Partial(next)) => opening = next,
            Ok(Upgrade::Open {
                connection,
                head_len,
            }) => {
                if error.is_some() || head_len != head {
                    return Err(format!(
                        "opened at {head_len} of {head}, expected {error:?}"
                    ));
                }
                let mut rest = buffered[head_len..].to_vec();
                rest.extend_from_slice(&response[buffered.len()..]);
                return Ok(Some((connection, rest)));
            }
            Err(found) if Some(found) == error => return Ok(None),
            Err(found) => {
                return Err(format!(
                    "handshake failed with {found:?}, expected {error:?}"
                ));
            }
        }
    }
    Err("the handshake never finished".to_owned())
}

fn respond(rng: &mut Rng, key: &str) -> (Vec<u8>, usize, Option<HandshakeError>) {
    let mut hash = sha1::Sha1::new();
    hash.update(key.as_bytes());
    hash.update(b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11");
    let accept = ct_base64::encode(&hash.finalize(), ct_base64::Alphabet::Standard);
    let (accept, status, extra, error) = match rng.below(12) {
        0 => (
            "AAAAAAAAAAAAAAAAAAAAAAAAAAA=".to_owned(),
            101,
            "",
            Some(HandshakeError::Accept),
        ),
        1 => (accept, 200, "", Some(HandshakeError::Status(200))),
        2 => (
            accept,
            101,
            "Sec-WebSocket-Extensions: permessage-deflate\r\n",
            Some(HandshakeError::Extension),
        ),
        _ => (accept, 101, "", None),
    };
    let mut response = format!(
        "HTTP/1.1 {status} Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\n{extra}\r\n"
    )
    .into_bytes();
    let head = response.len();
    let early = if rng.chance(3) {
        vec![0x8a, 0x00]
    } else {
        Vec::new()
    };
    response.extend_from_slice(&early);
    (response, head, error)
}

fn send(
    rng: &mut Rng,
    connection: &mut Connection,
    client_sends: &mut Vec<(u8, Vec<u8>)>,
    wire: &mut Vec<u8>,
) {
    if connection.state() != State::Open {
        return;
    }
    let mut out = vec![0; 80_000];
    let len = rng.below(if rng.chance(8) { 70_000 } else { 2_500 });
    let mask = rng.mask();
    match rng.below(3) {
        0 => {
            let payload = rng.bytes(len);
            let written = connection.send_binary(&payload, mask, &mut out).unwrap();
            wire.extend_from_slice(&out[..written]);
            client_sends.push((2, payload));
        }
        1 => {
            let payload = rng.bytes(len);
            out[HEADER_BYTES_MAX..HEADER_BYTES_MAX + len].copy_from_slice(&payload);
            let range = connection
                .send_binary_in_place(&mut out, len, mask)
                .unwrap();
            wire.extend_from_slice(&out[range]);
            client_sends.push((2, payload));
        }
        _ => {
            let text = rng.text(len / 4);
            let written = connection.send_text(&text, mask, &mut out).unwrap();
            wire.extend_from_slice(&out[..written]);
            client_sends.push((1, text.into_bytes()));
        }
    }
}

fn feed(
    rng: &mut Rng,
    connection: &mut Connection,
    input: &[u8],
    seen: &mut Vec<Seen>,
    client_wire: &mut Vec<u8>,
    client_sends: &mut Vec<(u8, Vec<u8>)>,
) -> Result<(), ReceiveError> {
    let mut at = 0;
    while at < input.len() {
        let chunk = &input[at..(at + 1 + rng.below(CHUNK_BYTES_MAX)).min(input.len())];
        at += chunk.len();
        let mut rest = chunk;
        // Bound: each receive consumes a byte or yields an event, at most RECEIVES_MAX per chunk.
        for _ in 0..RECEIVES_MAX {
            if rest.is_empty() {
                break;
            }
            let received = connection.receive(rest)?;
            if let Some(event) = received.event {
                seen.push(Seen::of(event));
            }
            rest = &rest[received.consumed..];
            let mut out = [0; 256];
            if let Some(len) = connection.poll_transmit(rng.mask(), &mut out).unwrap() {
                client_wire.extend_from_slice(&out[..len]);
            }
        }
        if rng.chance(4) {
            send(rng, connection, client_sends, client_wire);
        }
    }
    Ok(())
}

fn run(start: u64, canary: Option<&str>) -> Result<(u64, String), String> {
    let mut rng = Rng(std::cell::Cell::new(start));
    let mut log = Vec::new();
    let Some((mut connection, early)) = handshake(&mut rng, &mut log)? else {
        return Ok((digest(&log), "handshake refused".to_owned()));
    };
    if let Some(name) = canary {
        assert!(sim::arm(&mut connection, name));
    }
    let mut script = script(&mut rng);
    let mut wire = early.clone();
    wire.append(&mut script.wire);
    let mut expected = if early.is_empty() {
        Vec::new()
    } else {
        vec![Seen::Pong(Vec::new())]
    };
    expected.append(&mut script.expected);
    let mut seen = Vec::new();
    let mut client_wire = Vec::new();
    let mut client_sends = Vec::new();
    for _ in 0..rng.below(SENDS_MAX) {
        send(
            &mut rng,
            &mut connection,
            &mut client_sends,
            &mut client_wire,
        );
    }
    let outcome = feed(
        &mut rng,
        &mut connection,
        &wire,
        &mut seen,
        &mut client_wire,
        &mut client_sends,
    );
    match (outcome, script.error) {
        (Err(found), Some(error)) if found == error => {}
        (Ok(()), None) => {}
        (outcome, error) => return Err(format!("ended with {outcome:?}, expected {error:?}")),
    }
    if script.error.is_none() && !script.server_closes {
        client_close(
            &mut rng,
            &mut connection,
            &mut expected,
            &mut seen,
            &mut client_wire,
            &mut client_sends,
        )?;
    }
    check(
        &script,
        &expected,
        &seen,
        &client_sends,
        &client_wire,
        &connection,
    )?;
    log.extend_from_slice(format!("{seen:?}").as_bytes());
    log.extend_from_slice(&client_wire);
    let reached = match (script.error, script.server_closes) {
        (Some(error), _) => format!("{error:?}"),
        (None, true) => "server closes".to_owned(),
        (None, false) => "client closes".to_owned(),
    };
    Ok((digest(&log), reached))
}

fn client_close(
    rng: &mut Rng,
    connection: &mut Connection,
    expected: &mut Vec<Seen>,
    seen: &mut Vec<Seen>,
    client_wire: &mut Vec<u8>,
    client_sends: &mut Vec<(u8, Vec<u8>)>,
) -> Result<(), String> {
    let mut out = [0; 256];
    let len = connection
        .close(
            Some(Close {
                code: 1000,
                reason: "bye",
            }),
            rng.mask(),
            &mut out,
        )
        .unwrap();
    client_wire.extend_from_slice(&out[..len]);
    client_sends.push((8, b"\x03\xe8bye".to_vec()));
    let mut tail = Vec::new();
    let ping = rng.bytes(rng.below(10));
    tail.extend(frame(rng, 0x89, &ping));
    expected.push(Seen::Ping(ping));
    tail.extend(frame(rng, 0x88, b"\x03\xe8"));
    expected.push(Seen::Close(Some((1000, String::new()))));
    feed(rng, connection, &tail, seen, client_wire, client_sends).map_err(|e| format!("{e}"))?;
    if connection.state() != State::Closed {
        return Err(format!("the client closed into {:?}", connection.state()));
    }
    Ok(())
}

fn check(
    script: &Script,
    expected: &[Seen],
    seen: &[Seen],
    client_sends: &[(u8, Vec<u8>)],
    client_wire: &[u8],
    connection: &Connection,
) -> Result<(), String> {
    if script.error.is_some() {
        if seen.len() > expected.len() || seen != &expected[..seen.len()] {
            return Err("events before the fault differ".to_owned());
        }
    } else if seen != expected {
        let at = seen.iter().zip(expected).position(|(a, b)| a != b);
        return Err(format!(
            "events differ at {at:?}: {} seen, {} expected",
            seen.len(),
            expected.len()
        ));
    }
    let mut server = ModelServer {
        received: client_wire.to_vec(),
        messages: Vec::new(),
    };
    server.decode()?;
    let pongs: Vec<&Vec<u8>> = server
        .messages
        .iter()
        .filter(|(op, _)| *op == 10)
        .map(|(_, p)| p)
        .collect();
    let owed: Vec<&Vec<u8>> = script.pongs.iter().collect();
    if script.error.is_none() && pongs != owed {
        return Err(format!("{} pongs for {} pings", pongs.len(), owed.len()));
    }
    let data: Vec<(u8, Vec<u8>)> = server
        .messages
        .iter()
        .filter(|(op, _)| *op != 10)
        .cloned()
        .collect();
    let mut wanted = client_sends.to_vec();
    if let Some(reply) = &script.close_reply
        && script.error.is_none()
    {
        wanted.push((8, reply.clone()));
        if connection.state() != State::Closed {
            return Err("the client never echoed the close".to_owned());
        }
    }
    if data != wanted {
        return Err(format!(
            "the server read {} client frames, expected {}",
            data.len(),
            wanted.len()
        ));
    }
    Ok(())
}

fn digest(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3)
    })
}

fn seeds(canary: Option<&str>) -> Result<(u64, BTreeSet<String>), (u64, String)> {
    let mut all = 0u64;
    let mut reached = BTreeSet::new();
    for seed in 0..SEEDS {
        let (digest, outcome) = run(seed, canary).map_err(|e| (seed, e))?;
        all = all.rotate_left(7) ^ digest;
        reached.insert(outcome);
    }
    Ok((all, reached))
}

#[test]
fn seeds_replay() {
    let (first, reached) = seeds(None).unwrap_or_else(|(seed, e)| panic!("seed {seed}: {e}"));
    let (second, _) = seeds(None).unwrap();
    assert_eq!(first, second);
    let mut wanted: BTreeSet<String> = FAULTS
        .iter()
        .map(|(_, error)| format!("{error:?}"))
        .collect();
    wanted.extend(["handshake refused", "server closes", "client closes"].map(str::to_owned));
    assert_eq!(reached, wanted);
    assert_eq!(
        first, SEEDS_DIGEST,
        "the committed digest of the seeds changed: {first:#x}"
    );
}

#[test]
fn canaries_fail_a_seed() {
    for (name, _) in sim::CANARIES {
        match seeds(Some(name)) {
            Ok(_) => panic!("canary {name} failed no seed"),
            Err((seed, error)) => println!("canary {name} fails seed {seed}: {error}"),
        }
    }
}

#[test]
#[ignore = "hunts fresh seeds: SIM_FROM and SIM_COUNT"]
fn hunt() {
    let from: u64 = std::env::var("SIM_FROM")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1 << 32);
    let count: u64 = std::env::var("SIM_COUNT")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(10_000);
    for seed in from..from + count {
        if let Err(error) = run(seed, None).map(|_| ()) {
            panic!("seed {seed}: {error}");
        }
    }
}
