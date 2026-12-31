use alloc::vec::Vec;

pub const PORT: u16 = 443;
pub const HOST_MAX: usize = 253;
pub const LABEL_MAX: usize = 63;
pub const RECORD_MAX: usize = 16_640;
pub const HELLO_MAX: usize = 32 * 1024;
pub const ALPN: &[u8] = b"http/1.1";
const HANDSHAKE: u8 = 22;
const CLIENT_HELLO: u8 = 1;
const EXT_SNI: u16 = 0;
const EXT_ALPN: u16 = 16;
const EXT_SESSION_TICKET: u16 = 35;
const EXT_PSK: u16 = 41;
const EXT_EARLY_DATA: u16 = 42;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Port,
    Host,
    NotTls,
    Incomplete,
    Sni,
    Alpn,
    EarlyData,
    Psk,
    SessionTicket,
}

impl Refusal {
    pub fn sentence(self) -> &'static str {
        match self {
            Refusal::Port => "the Nox demo network's exits accept port 443 only",
            Refusal::Host => "the exits accept a DNS name only, not an address",
            Refusal::NotTls => "the first bytes are not TLS handshake records",
            Refusal::Incomplete => "the first bytes are not one complete ClientHello",
            Refusal::Sni => "the ClientHello names another server than the tunnel's host",
            Refusal::Alpn => "the ClientHello must offer exactly http/1.1",
            Refusal::EarlyData => "the exits refuse TLS early data",
            Refusal::Psk => "the exits refuse pre-shared-key resumption",
            Refusal::SessionTicket => "the exits refuse a non-empty session ticket",
        }
    }
}

pub fn check_target(host: &str, port: u16) -> Result<(), Refusal> {
    if port != PORT {
        return Err(Refusal::Port);
    }
    if host.is_empty() || host.len() > HOST_MAX {
        return Err(Refusal::Host);
    }
    let mut last = "";
    for label in host.split('.') {
        let good = !label.is_empty()
            && label.len() <= LABEL_MAX
            && label
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-');
        if !good {
            return Err(Refusal::Host);
        }
        last = label;
    }
    if last.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(Refusal::Host);
    }
    Ok(())
}

pub fn hello_message(first: &[u8]) -> Result<Vec<u8>, Refusal> {
    let (message, used) = hello_prefix(first)?;
    if used != first.len() {
        return Err(Refusal::Incomplete);
    }
    Ok(message)
}

fn wanted(message: &[u8]) -> Result<Option<usize>, Refusal> {
    let Some(&[kind, high, middle, low]) = message.get(..4) else {
        return Ok(None);
    };
    if kind != CLIENT_HELLO {
        return Err(Refusal::NotTls);
    }
    let len = (usize::from(high) << 16) | (usize::from(middle) << 8) | usize::from(low);
    Ok(Some(4 + len))
}

pub fn hello_prefix(first: &[u8]) -> Result<(Vec<u8>, usize), Refusal> {
    let mut message = Vec::new();
    let mut used = 0;
    // Bound: each turn consumes one record of `first`, and `HELLO_MAX` caps the message.
    loop {
        if let Some(total) = wanted(&message)? {
            if message.len() == total {
                return Ok((message, used));
            }
            if message.len() > total {
                return Err(Refusal::Incomplete);
            }
        }
        let rest = first.get(used..).unwrap_or_default();
        let Some(&[kind, major, minor, high, low]) = rest.get(..5) else {
            return Err(Refusal::Incomplete);
        };
        let version = u16::from_be_bytes([major, minor]);
        if kind != HANDSHAKE || !matches!(version, 0x0301 | 0x0303) {
            return Err(Refusal::NotTls);
        }
        let len = usize::from(u16::from_be_bytes([high, low]));
        if len == 0 || len > RECORD_MAX || message.len() + len > HELLO_MAX {
            return Err(Refusal::NotTls);
        }
        let body = rest.get(5..5 + len).ok_or(Refusal::Incomplete)?;
        message.extend_from_slice(body);
        used += 5 + len;
    }
}

pub fn hello_complete(first: &[u8]) -> bool {
    hello_message(first).is_ok()
}

struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn take(&mut self, len: usize) -> Result<&'a [u8], Refusal> {
        if len > self.0.len() {
            return Err(Refusal::Incomplete);
        }
        let (head, rest) = self.0.split_at(len);
        self.0 = rest;
        Ok(head)
    }

    fn u8_len(&mut self) -> Result<&'a [u8], Refusal> {
        let len = usize::from(*self.take(1)?.first().ok_or(Refusal::Incomplete)?);
        self.take(len)
    }

    fn u16(&mut self) -> Result<u16, Refusal> {
        let bytes = self.take(2)?;
        let bytes: [u8; 2] = bytes.try_into().map_err(|_| Refusal::Incomplete)?;
        Ok(u16::from_be_bytes(bytes))
    }

    fn u16_len(&mut self) -> Result<&'a [u8], Refusal> {
        let len = usize::from(self.u16()?);
        self.take(len)
    }
}

pub fn check_hello(first: &[u8], host: &str) -> Result<(), Refusal> {
    let message = hello_message(first)?;
    check_message(&message, host)
}

pub fn check_message(message: &[u8], host: &str) -> Result<(), Refusal> {
    let mut hello = Cursor(message.get(4..).unwrap_or_default());
    hello.take(2 + 32)?;
    hello.u8_len()?;
    hello.u16_len()?;
    hello.u8_len()?;
    let mut extensions = Cursor(hello.u16_len()?);
    let (mut sni, mut alpn) = (false, false);
    // Bound: each turn consumes one extension of the finite list.
    while !extensions.0.is_empty() {
        let kind = extensions.u16()?;
        let body = extensions.u16_len()?;
        match kind {
            EXT_SNI => sni = sni_matches(body, host)?,
            EXT_ALPN => alpn = alpn_exact(body)?,
            EXT_EARLY_DATA => return Err(Refusal::EarlyData),
            EXT_PSK => return Err(Refusal::Psk),
            EXT_SESSION_TICKET if !body.is_empty() => return Err(Refusal::SessionTicket),
            _ => {}
        }
    }
    if !sni {
        return Err(Refusal::Sni);
    }
    if !alpn {
        return Err(Refusal::Alpn);
    }
    Ok(())
}

fn sni_matches(body: &[u8], host: &str) -> Result<bool, Refusal> {
    let mut list = Cursor(body);
    let mut names = Cursor(list.u16_len()?);
    let kind = names.take(1)?;
    let name = names.u16_len()?;
    Ok(kind == [0] && names.0.is_empty() && name.eq_ignore_ascii_case(host.as_bytes()))
}

fn alpn_exact(body: &[u8]) -> Result<bool, Refusal> {
    let mut list = Cursor(body);
    let mut protocols = Cursor(list.u16_len()?);
    let only = protocols.u8_len()?;
    Ok(only == ALPN && protocols.0.is_empty())
}
