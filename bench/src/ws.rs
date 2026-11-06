//! A WebSocket client over a blocking `TcpStream`: what CDP and WebDriver BiDi
//! need, which is text frames to a loopback or forwarded port.

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::sync::atomic::{AtomicU32, Ordering};

const MAX_MESSAGE: usize = 256 * 1024 * 1024;
static MASK: AtomicU32 = AtomicU32::new(0x9e37_79b9);

/// A message from the server.
#[derive(Debug, PartialEq)]
pub enum Message {
    Text(String),
    Ping(Vec<u8>),
    Close,
}

/// Opens `ws://host:port/path`, and returns the two halves of the stream.
pub fn connect(url: &str) -> io::Result<(Reader, Writer)> {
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
            partial: Vec::new(),
        },
        Writer { stream },
    ))
}

fn read_head(stream: &mut TcpStream) -> io::Result<String> {
    let mut head = Vec::new();
    let mut byte = [0u8];
    while !head.ends_with(b"\r\n\r\n") {
        stream.read_exact(&mut byte)?;
        head.push(byte[0]);
        if head.len() > 16 * 1024 {
            return Err(io::Error::other("WebSocket upgrade head too long"));
        }
    }
    Ok(String::from_utf8_lossy(&head).into_owned())
}

pub struct Reader {
    stream: TcpStream,
    /// Fragments of a text message, kept across a ping that lands between them.
    partial: Vec<u8>,
}

impl Reader {
    /// The next text message, ping, or close. Joins fragments.
    pub fn next(&mut self) -> io::Result<Message> {
        read_message(&mut self.stream, &mut self.partial)
    }
}

fn read_message(stream: &mut impl Read, text: &mut Vec<u8>) -> io::Result<Message> {
    loop {
        let mut head = [0u8; 2];
        stream.read_exact(&mut head)?;
        let fin = head[0] & 0x80 != 0;
        let opcode = head[0] & 0x0f;
        let masked = head[1] & 0x80 != 0;
        let mut len = u64::from(head[1] & 0x7f);
        if len == 126 {
            let mut ext = [0u8; 2];
            stream.read_exact(&mut ext)?;
            len = u64::from(u16::from_be_bytes(ext));
        } else if len == 127 {
            let mut ext = [0u8; 8];
            stream.read_exact(&mut ext)?;
            len = u64::from_be_bytes(ext);
        }
        if len as usize + text.len() > MAX_MESSAGE {
            return Err(io::Error::other("WebSocket message too long"));
        }
        let mut mask = [0u8; 4];
        if masked {
            stream.read_exact(&mut mask)?;
        }
        let mut payload = vec![0u8; len as usize];
        stream.read_exact(&mut payload)?;
        if masked {
            for (i, b) in payload.iter_mut().enumerate() {
                *b ^= mask[i % 4];
            }
        }
        match opcode {
            0..=2 => {
                text.extend_from_slice(&payload);
                if fin {
                    return String::from_utf8(std::mem::take(text))
                        .map(Message::Text)
                        .map_err(io::Error::other);
                }
            }
            8 => return Ok(Message::Close),
            9 => return Ok(Message::Ping(payload)),
            _ => {}
        }
    }
}

pub struct Writer {
    stream: TcpStream,
}

impl Writer {
    pub fn text(&mut self, text: &str) -> io::Result<()> {
        self.frame(0x1, text.as_bytes())
    }

    pub fn pong(&mut self, payload: &[u8]) -> io::Result<()> {
        self.frame(0xa, payload)
    }

    fn frame(&mut self, opcode: u8, payload: &[u8]) -> io::Result<()> {
        let out = encode_frame(opcode, payload, next_mask());
        self.stream.write_all(&out)
    }
}

fn next_mask() -> [u8; 4] {
    MASK.fetch_add(0x9e37_79b9, Ordering::Relaxed).to_be_bytes()
}

fn encode_frame(opcode: u8, payload: &[u8], mask: [u8; 4]) -> Vec<u8> {
    let mut out = Vec::with_capacity(payload.len() + 14);
    out.push(0x80 | opcode);
    match payload.len() {
        len @ 0..=125 => out.push(0x80 | len as u8),
        len @ 126..=0xffff => {
            out.push(0x80 | 126);
            out.extend_from_slice(&(len as u16).to_be_bytes());
        }
        len => {
            out.push(0x80 | 127);
            out.extend_from_slice(&(len as u64).to_be_bytes());
        }
    }
    out.extend_from_slice(&mask);
    out.extend(payload.iter().enumerate().map(|(i, b)| b ^ mask[i % 4]));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn roundtrip(len: usize) {
        let payload = "x".repeat(len);
        let frame = encode_frame(0x1, payload.as_bytes(), [1, 2, 3, 4]);
        let message = read_message(&mut frame.as_slice(), &mut Vec::new()).unwrap();
        assert_eq!(message, Message::Text(payload));
    }

    #[test]
    fn frames_round_trip_at_each_length_encoding() {
        roundtrip(0);
        roundtrip(125);
        roundtrip(126);
        roundtrip(65_535);
        roundtrip(65_536);
    }

    #[test]
    fn joins_fragments() {
        let frames = [0x01, 2, b'a', b'b', 0x80, 1, b'c'];
        assert_eq!(
            read_message(&mut frames.as_slice(), &mut Vec::new()).unwrap(),
            Message::Text("abc".into())
        );
    }

    #[test]
    fn keeps_fragments_across_a_ping() {
        let frames = [0x01, 2, b'a', b'b', 0x89, 1, b'p', 0x80, 1, b'c'];
        let (mut stream, mut partial) = (frames.as_slice(), Vec::new());
        assert_eq!(
            read_message(&mut stream, &mut partial).unwrap(),
            Message::Ping(vec![b'p'])
        );
        assert_eq!(
            read_message(&mut stream, &mut partial).unwrap(),
            Message::Text("abc".into())
        );
    }

    #[test]
    fn reads_ping_and_close() {
        let ping = [0x89, 1, b'p'];
        assert_eq!(
            read_message(&mut ping.as_slice(), &mut Vec::new()).unwrap(),
            Message::Ping(vec![b'p'])
        );
        let close = [0x88, 0];
        assert_eq!(
            read_message(&mut close.as_slice(), &mut Vec::new()).unwrap(),
            Message::Close
        );
    }
}
