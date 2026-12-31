use core::fmt;

use ct_base64::{Alphabet, encode_to_slice};
use http1::{HeadError, ResponseHead, parse_head};

use crate::connection::Connection;

pub const NONCE_BYTES: usize = 16;

pub const KEY_BYTES: usize = 24;

pub const ACCEPT_BYTES: usize = 28;

pub const HOST_BYTES_MAX: usize = 255;

pub const PATH_BYTES_MAX: usize = 2048;

const GUID: &[u8] = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11";
const PORT_BYTES_MAX: usize = 6;
const METHOD: &[u8] = b"GET ";
const VERSION_HOST: &[u8] = b" HTTP/1.1\r\nHost: ";
const FIELDS: &[u8] = b"\r\nConnection: Upgrade\r\nUpgrade: websocket\r\nSec-WebSocket-Version: 13\r\nSec-WebSocket-Key: ";
const END: &[u8] = b"\r\n\r\n";
const STATUS_SWITCHING: u16 = 101;

pub const REQUEST_BYTES_MAX: usize = METHOD.len()
    + PATH_BYTES_MAX
    + VERSION_HOST.len()
    + HOST_BYTES_MAX
    + PORT_BYTES_MAX
    + FIELDS.len()
    + KEY_BYTES
    + END.len();

const _: () = assert!(ct_base64::text_len(NONCE_BYTES, Alphabet::Standard) == KEY_BYTES);
const _: () = assert!(ct_base64::text_len(sha1::DIGEST_LEN, Alphabet::Standard) == ACCEPT_BYTES);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scheme {
    Ws,
    Wss,
}

impl Scheme {
    pub const fn default_port(self) -> u16 {
        match self {
            Self::Ws => 80,
            Self::Wss => 443,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Target<'a> {
    pub scheme: Scheme,
    pub host: &'a str,
    pub port: u16,
    pub path: &'a str,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RequestError {
    Host,
    Path,
    BufferTooSmall { needed: usize },
}

impl fmt::Display for RequestError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Host => formatter.write_str(
                "the host must be a name or a bracketed IPv6 literal of at most 255 bytes",
            ),
            Self::Path => formatter.write_str(
                "the path must start with `/` and hold at most 2048 visible ASCII bytes",
            ),
            Self::BufferTooSmall { needed } => {
                write!(
                    formatter,
                    "the output buffer is too small; the request needs {needed} bytes"
                )
            }
        }
    }
}

impl core::error::Error for RequestError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HandshakeError {
    Head(HeadError),
    Version,
    Status(u16),
    Upgrade,
    Connection,
    Accept,
    Extension,
    Subprotocol,
}

impl fmt::Display for HandshakeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Head(error) => write!(formatter, "the response head is malformed: {error:?}"),
            Self::Version => formatter.write_str("the response is not HTTP/1.1"),
            Self::Status(status) => {
                write!(
                    formatter,
                    "the server answered {status}, not 101 Switching Protocols"
                )
            }
            Self::Upgrade => formatter.write_str("the response lacks `Upgrade: websocket`"),
            Self::Connection => formatter.write_str("the response lacks `Connection: Upgrade`"),
            Self::Accept => formatter.write_str(
                "the response's Sec-WebSocket-Accept is missing, repeated or wrong for the key",
            ),
            Self::Extension => {
                formatter.write_str("the server negotiated an extension the client didn't offer")
            }
            Self::Subprotocol => {
                formatter.write_str("the server chose a subprotocol the client didn't offer")
            }
        }
    }
}

impl core::error::Error for HandshakeError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Opening {
    accept: [u8; ACCEPT_BYTES],
}

#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "a handshake ends once, and its connection moves once into its owner"
)]
pub enum Upgrade {
    Partial(Opening),
    Open {
        connection: Connection,
        head_len: usize,
    },
}

const IPV6_TEXT_BYTES_MAX: usize = 45;

struct Text<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> fmt::Write for Text<N> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let end = self.len + text.len();
        let to = self.bytes.get_mut(self.len..end).ok_or(fmt::Error)?;
        to.copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}

fn ipv6_is_canonical(literal: &[u8]) -> bool {
    let Ok(text) = core::str::from_utf8(literal) else {
        return false;
    };
    let Ok(address) = text.parse::<core::net::Ipv6Addr>() else {
        return false;
    };
    let mut canonical = Text {
        bytes: [0; IPV6_TEXT_BYTES_MAX],
        len: 0,
    };
    if fmt::write(&mut canonical, format_args!("{address}")).is_err() {
        return false;
    }
    canonical
        .bytes
        .get(..canonical.len)
        .is_some_and(|form| form.eq_ignore_ascii_case(literal))
}

fn ends_in_a_number(host: &[u8]) -> bool {
    let host = host.strip_suffix(b".").unwrap_or(host);
    let last = host.rsplit(|byte| *byte == b'.').next().unwrap_or_default();
    if last.iter().all(u8::is_ascii_digit) && !last.is_empty() {
        return true;
    }
    match last {
        [b'0', b'x' | b'X', rest @ ..] => rest.iter().all(u8::is_ascii_hexdigit),
        _ => false,
    }
}

fn host_is_valid(host: &[u8]) -> bool {
    if host.is_empty() || host.len() > HOST_BYTES_MAX {
        return false;
    }
    if let Some(inner) = host.strip_prefix(b"[") {
        return inner.strip_suffix(b"]").is_some_and(ipv6_is_canonical);
    }
    if ends_in_a_number(host) {
        return core::str::from_utf8(host)
            .is_ok_and(|text| text.parse::<core::net::Ipv4Addr>().is_ok());
    }
    host.iter()
        .all(|byte| byte.is_ascii_alphanumeric() || b"-._~!$&'()*+,;=".contains(byte))
}

fn path_is_valid(path: &[u8]) -> bool {
    path.first() == Some(&b'/')
        && path.len() <= PATH_BYTES_MAX
        && path
            .iter()
            .all(|byte| byte.is_ascii_alphanumeric() || b"-._~!$&'()*+,;=:@/?%".contains(byte))
}

struct Writer<'a> {
    out: &'a mut [u8],
    at: usize,
}

impl Writer<'_> {
    fn put(&mut self, bytes: &[u8]) {
        if let Some(to) = self.out.get_mut(self.at..self.at + bytes.len()) {
            to.copy_from_slice(bytes);
        }
        self.at += bytes.len();
    }

    fn put_lowercase(&mut self, bytes: &[u8]) {
        if let Some(to) = self.out.get_mut(self.at..self.at + bytes.len()) {
            to.copy_from_slice(bytes);
            to.make_ascii_lowercase();
        }
        self.at += bytes.len();
    }
}

fn port_text(port: u16, digits: &mut [u8; PORT_BYTES_MAX]) -> usize {
    digits[0] = b':';
    let mut value = port;
    let mut len = 1;
    let mut reversed = [0u8; PORT_BYTES_MAX - 1];
    // Bound: a u16 has at most five decimal digits.
    for slot in &mut reversed {
        *slot = b'0' + u8::try_from(value % 10).unwrap_or_default();
        value /= 10;
        len += 1;
        if value == 0 {
            break;
        }
    }
    let count = len - 1;
    // Bound: at most five digits.
    for (to, from) in digits
        .iter_mut()
        .skip(1)
        .zip(reversed.iter().take(count).rev())
    {
        *to = *from;
    }
    len
}

pub fn accept_for(key: &[u8; KEY_BYTES]) -> [u8; ACCEPT_BYTES] {
    let mut hash = sha1::Sha1::new();
    hash.update(key);
    hash.update(GUID);
    let digest = hash.finalize();
    let mut accept = [0; ACCEPT_BYTES];
    let encoded = encode_to_slice(&digest, &mut accept, Alphabet::Standard);
    assert!(encoded.is_ok(), "the accept text is 28 bytes");
    accept
}

pub fn key_for(nonce: &[u8; NONCE_BYTES]) -> [u8; KEY_BYTES] {
    let mut key = [0; KEY_BYTES];
    let encoded = encode_to_slice(nonce, &mut key, Alphabet::Standard);
    assert!(encoded.is_ok(), "the key text is 24 bytes");
    key
}

pub fn open(
    target: &Target<'_>,
    nonce: &[u8; NONCE_BYTES],
    out: &mut [u8],
) -> Result<(Opening, usize), RequestError> {
    let host = target.host.as_bytes();
    let path = target.path.as_bytes();
    if !host_is_valid(host) {
        return Err(RequestError::Host);
    }
    if !path_is_valid(path) {
        return Err(RequestError::Path);
    }
    let mut port = [0; PORT_BYTES_MAX];
    let port_len = if target.port == target.scheme.default_port() {
        0
    } else {
        port_text(target.port, &mut port)
    };
    let key = key_for(nonce);
    let needed = METHOD.len()
        + path.len()
        + VERSION_HOST.len()
        + host.len()
        + port_len
        + FIELDS.len()
        + KEY_BYTES
        + END.len();
    if out.len() < needed {
        return Err(RequestError::BufferTooSmall { needed });
    }
    let mut writer = Writer { out, at: 0 };
    writer.put(METHOD);
    writer.put(path);
    writer.put(VERSION_HOST);
    writer.put_lowercase(host);
    writer.put(port.get(..port_len).unwrap_or_default());
    writer.put(FIELDS);
    writer.put(&key);
    writer.put(END);
    assert!(writer.at == needed, "the request fills its measured length");
    Ok((
        Opening {
            accept: accept_for(&key),
        },
        needed,
    ))
}

fn has_token(value: &[u8], token: &[u8]) -> bool {
    value
        .split(|byte| *byte == b',')
        .any(|item| item.trim_ascii().eq_ignore_ascii_case(token))
}

impl Opening {
    pub fn read_response(self, input: &[u8]) -> Result<Upgrade, HandshakeError> {
        let Some((head, head_len)) = parse_head(input).map_err(HandshakeError::Head)? else {
            return Ok(Upgrade::Partial(self));
        };
        self.check(&head)?;
        Ok(Upgrade::Open {
            connection: Connection::new(),
            head_len,
        })
    }

    fn check(&self, head: &ResponseHead) -> Result<(), HandshakeError> {
        if head.status != STATUS_SWITCHING {
            return Err(HandshakeError::Status(head.status));
        }
        if head.minor_version != 1 {
            return Err(HandshakeError::Version);
        }
        let upgrade = head.values("upgrade").next();
        if !upgrade.is_some_and(|value| value.eq_ignore_ascii_case(b"websocket")) {
            return Err(HandshakeError::Upgrade);
        }
        if !head
            .values("connection")
            .any(|value| has_token(value, b"upgrade"))
        {
            return Err(HandshakeError::Connection);
        }
        let mut accepts = head.values("sec-websocket-accept");
        if accepts.next() != Some(&self.accept[..]) || accepts.next().is_some() {
            return Err(HandshakeError::Accept);
        }
        if head.values("sec-websocket-extensions").next().is_some() {
            return Err(HandshakeError::Extension);
        }
        if head.values("sec-websocket-protocol").next().is_some() {
            return Err(HandshakeError::Subprotocol);
        }
        Ok(())
    }
}
