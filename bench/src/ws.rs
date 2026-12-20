use std::io::{self, Read, Write};
use std::net::TcpStream;

const MESSAGE_LEN_MAX: usize = 256 * 1024 * 1024;
const HEAD_LEN_MAX: usize = 16 * 1024;
const PAYLOAD_CHUNK_LEN: usize = 16 * 1024;
const MASK_STEP: u32 = 0x9e37_79b9;

const FIN: u8 = 0x80;
const MASKED: u8 = 0x80;
const OPCODE_BITS: u8 = 0x0f;
const LEN_BITS: u8 = 0x7f;
const LEN_7BIT_MAX: u8 = 125;
const LEN_16BIT: u8 = 126;
const LEN_64BIT: u8 = 127;
const OPCODE_TEXT: u8 = 0x1;
const OPCODE_CLOSE: u8 = 0x8;
const OPCODE_PING: u8 = 0x9;
const OPCODE_PONG: u8 = 0xa;

#[derive(Debug, PartialEq)]
pub(crate) enum Message {
    Text(String),
    Ping(Vec<u8>),
    Close,
}

pub(crate) fn connect(url: &str) -> io::Result<(Reader, Writer)> {
    let rest = url
        .strip_prefix("ws://")
        .ok_or_else(|| io::Error::other(format!("not a ws:// URL: {url}")))?;
    let (host, path) = rest.split_at(rest.find('/').unwrap_or(rest.len()));
    let path = if path.is_empty() { "/" } else { path };
    let mut stream = TcpStream::connect(host)?;
    stream.set_nodelay(true)?;
    write!(
        stream,
        "GET {path} HTTP/1.1\r\nHost: {host}\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n"
    )?;
    let head = read_head(&mut stream)?;
    if !head.starts_with("HTTP/1.1 101") {
        return Err(io::Error::other(format!(
            "WebSocket upgrade refused: {}",
            head.lines().next().unwrap_or("")
        )));
    }
    Ok((
        Reader {
            stream: stream.try_clone()?,
            buffers: Buffers::default(),
        },
        Writer {
            stream,
            mask: MASK_STEP,
        },
    ))
}

fn read_head(stream: &mut TcpStream) -> io::Result<String> {
    let mut head = Vec::new();
    let mut byte = [0u8];
    while !head.ends_with(b"\r\n\r\n") {
        stream.read_exact(&mut byte)?;
        head.extend_from_slice(&byte);
        if head.len() > HEAD_LEN_MAX {
            return Err(io::Error::other("WebSocket upgrade head too long"));
        }
    }
    Ok(String::from_utf8_lossy(&head).into_owned())
}

pub(crate) struct Reader {
    stream: TcpStream,
    buffers: Buffers,
}

#[derive(Default)]
struct Buffers {
    partial_text: Vec<u8>,
    payload: Vec<u8>,
}

impl Reader {
    pub(crate) fn next(&mut self) -> io::Result<Message> {
        read_message(&mut self.stream, &mut self.buffers)
    }
}

fn read_len(stream: &mut impl Read, short: u8, text_len: usize) -> io::Result<usize> {
    let len = match short {
        LEN_16BIT => {
            let mut ext = [0u8; 2];
            stream.read_exact(&mut ext)?;
            u64::from(u16::from_be_bytes(ext))
        }
        LEN_64BIT => {
            let mut ext = [0u8; 8];
            stream.read_exact(&mut ext)?;
            u64::from_be_bytes(ext)
        }
        _ => u64::from(short),
    };
    usize::try_from(len)
        .ok()
        .filter(|len| len.saturating_add(text_len) <= MESSAGE_LEN_MAX)
        .ok_or_else(|| io::Error::other("WebSocket message too long"))
}

fn read_payload(stream: &mut impl Read, len: usize, payload: &mut Vec<u8>) -> io::Result<()> {
    payload.clear();
    let mut chunk = [0u8; PAYLOAD_CHUNK_LEN];
    // Bound: each pass adds at least one byte toward `len`, or returns at EOF or a read error.
    while payload.len() < len {
        let want = (len - payload.len()).min(PAYLOAD_CHUNK_LEN);
        let read = match stream.read(chunk.get_mut(..want).unwrap_or_default()) {
            Ok(0) => return Err(io::Error::from(io::ErrorKind::UnexpectedEof)),
            Ok(read) => read,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        };
        payload.extend_from_slice(chunk.get(..read).unwrap_or_default());
    }
    Ok(())
}

fn read_message(stream: &mut impl Read, buffers: &mut Buffers) -> io::Result<Message> {
    let Buffers {
        partial_text: text,
        payload,
    } = buffers;
    // Bound: ends at a final data frame, a ping, a close or a read error; data grows only to MESSAGE_LEN_MAX.
    loop {
        let mut head = [0u8; 2];
        stream.read_exact(&mut head)?;
        let [first, second] = head;
        let fin = first & FIN != 0;
        let opcode = first & OPCODE_BITS;
        let masked = second & MASKED != 0;
        let len = read_len(stream, second & LEN_BITS, text.len())?;
        let mut mask = [0u8; 4];
        if masked {
            stream.read_exact(&mut mask)?;
        }
        read_payload(stream, len, payload)?;
        if masked {
            for (b, m) in payload.iter_mut().zip(mask.iter().cycle()) {
                *b ^= m;
            }
        }
        match opcode {
            0..=2 => {
                text.extend_from_slice(payload);
                if fin {
                    return String::from_utf8(std::mem::take(text))
                        .map(Message::Text)
                        .map_err(io::Error::other);
                }
            }
            OPCODE_CLOSE => return Ok(Message::Close),
            OPCODE_PING => return Ok(Message::Ping(std::mem::take(payload))),
            _ => {}
        }
    }
}

pub(crate) struct Writer {
    stream: TcpStream,
    mask: u32,
}

impl Writer {
    pub(crate) fn text(&mut self, text: &str) -> io::Result<()> {
        self.frame(OPCODE_TEXT, text.as_bytes())
    }

    pub(crate) fn pong(&mut self, payload: &[u8]) -> io::Result<()> {
        self.frame(OPCODE_PONG, payload)
    }

    fn frame(&mut self, opcode: u8, payload: &[u8]) -> io::Result<()> {
        let mask = self.mask.to_be_bytes();
        self.mask = self.mask.wrapping_add(MASK_STEP);
        let out = encode_frame(opcode, payload, mask);
        self.stream.write_all(&out)
    }
}

fn encode_frame(opcode: u8, payload: &[u8], mask: [u8; 4]) -> Vec<u8> {
    let mut out = Vec::with_capacity(payload.len() + 14);
    out.push(FIN | opcode);
    let len = payload.len();
    if let Ok(short) = u8::try_from(len)
        && short <= LEN_7BIT_MAX
    {
        out.push(MASKED | short);
    } else if let Ok(medium) = u16::try_from(len) {
        out.push(MASKED | LEN_16BIT);
        out.extend_from_slice(&medium.to_be_bytes());
    } else {
        out.push(MASKED | LEN_64BIT);
        out.extend_from_slice(&(len as u64).to_be_bytes());
    }
    out.extend_from_slice(&mask);
    out.extend(payload.iter().zip(mask.iter().cycle()).map(|(b, m)| b ^ m));
    out
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::{Buffers, Message, OPCODE_TEXT, encode_frame, read_message};

    fn cases<'a>(vectors: &'a Value, key: &str) -> &'a [Value] {
        let cases = vectors[key].as_array().unwrap();
        assert!(!cases.is_empty(), "ws.json has no {key} cases");
        cases
    }

    fn bytes(hex: &str) -> Vec<u8> {
        (0..hex.len())
            .step_by(2)
            .map(|at| u8::from_str_radix(&hex[at..at + 2], 16).unwrap())
            .collect()
    }

    fn message(expected: &Value) -> Message {
        if let Some(text) = expected["text"].as_str() {
            return Message::Text(text.to_owned());
        }
        if let Some(ping) = expected["ping"].as_str() {
            return Message::Ping(bytes(ping));
        }
        assert_eq!(expected["close"], true, "{expected}");
        Message::Close
    }

    #[test]
    fn frames_and_messages() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/ws.json")).unwrap();
        for case in cases(&vectors, "round_trip") {
            let length = usize::try_from(case["length"].as_u64().unwrap()).unwrap();
            let payload = "x".repeat(length);
            let mask: [u8; 4] = bytes(case["mask"].as_str().unwrap()).try_into().unwrap();
            let frame = encode_frame(OPCODE_TEXT, payload.as_bytes(), mask);
            let got = read_message(&mut frame.as_slice(), &mut Buffers::default()).unwrap();
            assert_eq!(got, Message::Text(payload), "{}", case["name"]);
        }
        for case in cases(&vectors, "read") {
            let frames = bytes(case["frames"].as_str().unwrap());
            let (mut stream, mut buffers) = (frames.as_slice(), Buffers::default());
            for expected in case["messages"].as_array().unwrap() {
                let got = read_message(&mut stream, &mut buffers).unwrap();
                assert_eq!(got, message(expected), "{}", case["name"]);
            }
        }
        for case in cases(&vectors, "refuse") {
            let frames = bytes(case["frames"].as_str().unwrap());
            let mut buffers = Buffers::default();
            let error = read_message(&mut frames.as_slice(), &mut buffers).unwrap_err();
            let kind = format!("{:?}", error.kind());
            assert_eq!(kind, case["kind"].as_str().unwrap(), "{}", case["name"]);
            let held_max = usize::try_from(case["held_max"].as_u64().unwrap()).unwrap();
            let held = buffers.payload.capacity() + buffers.partial_text.capacity();
            assert!(held <= held_max, "{}: holds {held} bytes", case["name"]);
        }
    }
}
