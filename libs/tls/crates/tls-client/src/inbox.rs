use alloc::vec::Vec;

use crate::codec::Reader;
use crate::connection::{MAX_CHANGE_CIPHER_SPEC, MAX_EMPTY_RECORDS};
use crate::error::{AlertDescription, Bound, Error, Reason};
use crate::messages::{self, MAX_HANDSHAKE_MESSAGE, extension_type as E};
use crate::record::{ContentType, HEADER_LEN, Header, MAX_PLAINTEXT, MAX_RECORD};
use crate::tls12::connection::message_len;
use crate::transcript::HELLO_RETRY_REQUEST_RANDOM;

pub(crate) const MAX_HELLO_INPUT: usize = 4 * MAX_RECORD;
pub(crate) const WARNING: u8 = 1;
pub(crate) const FATAL: u8 = 2;

#[derive(Clone, Copy)]
pub(crate) enum Version {
    Retry,
    Tls13,
    Tls12,
}

pub(crate) enum Taken {
    More,
    Decide(Version),
    Fail(Error),
}

enum Seen {
    More,
    Decide(Version),
}

pub(crate) struct Inbox {
    pub rx: Vec<u8>,
    pub hs: Vec<u8>,
    pub ccs: usize,
    empty: usize,
}

fn peek_version(body: &[u8]) -> Version {
    let mut r = Reader::new(body);
    let Ok(_) = r.u16() else {
        return Version::Tls13;
    };
    let Ok(random) = r.take(32) else {
        return Version::Tls13;
    };
    if random == HELLO_RETRY_REQUEST_RANDOM {
        return Version::Retry;
    }
    if r.vector(1, 0, 32).is_err() || r.u16().is_err() || r.u8().is_err() {
        return Version::Tls13;
    }
    if r.is_empty() {
        return Version::Tls12;
    }
    let Ok(block) = r.vector(2, 0, 0xffff) else {
        return Version::Tls13;
    };
    let mut br = Reader::new(block);
    let mut version = Version::Tls12;
    // Bound: each pass consumes at least four octets of a block of at most 65535, or ends the loop.
    while matches!(version, Version::Tls12) && !br.is_empty() {
        if found(&mut br) {
            version = Version::Tls13;
        }
    }
    version
}

fn found(br: &mut Reader<'_>) -> bool {
    match br.u16() {
        Ok(t) => br.vector(2, 0, 0xffff).is_err() || t == E::SUPPORTED_VERSIONS,
        Err(_) => true,
    }
}

pub(crate) fn first_message(hs: &[u8]) -> Result<Option<&[u8]>, Error> {
    match message_len(hs)? {
        Some(n) => Ok(hs.get(..n)),
        None => Ok(None),
    }
}

fn record_wanted(rx: &[u8]) -> usize {
    if rx.len() < HEADER_LEN {
        HEADER_LEN - rx.len()
    } else {
        HEADER_LEN + usize::from(Header::read(rx).len) - rx.len()
    }
}

fn record_start(rx: &[u8]) -> usize {
    let mut at = 0;
    // Bound: each pass moves past one whole record of at least HEADER_LEN octets.
    while rx.len() - at >= HEADER_LEN {
        let len = usize::from(Header::read(rx.get(at..).unwrap_or_default()).len);
        if at + HEADER_LEN + len > rx.len() {
            break;
        }
        at += HEADER_LEN + len;
    }
    at
}

fn alert_before_hello(interleaved: bool, fragment: &[u8]) -> Result<Seen, Error> {
    if interleaved {
        return Err(Error::Local(
            AlertDescription::UnexpectedMessage,
            Reason::UnexpectedRecord,
        ));
    }
    let (2, Some(code)) = (fragment.len(), fragment.get(1)) else {
        return Err(Error::decode());
    };
    let code = *code;
    match AlertDescription::from_code(code) {
        AlertDescription::UserCanceled => Ok(Seen::More),
        d => Err(Error::Peer(d)),
    }
}

pub(crate) fn alert_record(level: u8, a: AlertDescription) -> [u8; HEADER_LEN + 2] {
    [ContentType::Alert.code(), 3, 3, 0, 2, level, a.code()]
}

pub(crate) fn push_record(
    out: &mut Vec<u8>,
    t: ContentType,
    version: u16,
    msg: &[u8],
) -> Result<(), Error> {
    if msg.len() > MAX_PLAINTEXT {
        return Err(Error::Config);
    }
    let Ok(len) = u16::try_from(msg.len()) else {
        return Err(Error::Config);
    };
    let h = Header {
        content_type: t.code(),
        version,
        len,
    };
    out.extend_from_slice(&h.bytes());
    out.extend_from_slice(msg);
    Ok(())
}

impl Inbox {
    pub(crate) const fn new() -> Self {
        Self {
            rx: Vec::new(),
            hs: Vec::new(),
            ccs: 0,
            empty: 0,
        }
    }

    pub(crate) fn take(&mut self, data: &[u8]) -> (Taken, usize) {
        let mut used = 0;
        let mut at = record_start(&self.rx);
        // Bound: each pass takes at least one octet of `data`; `rx` stays within MAX_HELLO_INPUT.
        while used < data.len() {
            let want = record_wanted(self.rx.get(at..).unwrap_or_default());
            let n = want.min(data.len() - used);
            self.rx
                .extend_from_slice(data.get(used..used + n).unwrap_or_default());
            used += n;
            if self.rx.len() > MAX_HELLO_INPUT {
                let e = Error::Bound(AlertDescription::UnexpectedMessage, Bound::HandshakeMessage);
                return (Taken::Fail(e), used);
            }
            match self.seen(at) {
                Ok(Seen::More) => {}
                Ok(Seen::Decide(v)) => return (Taken::Decide(v), used),
                Err(e) => return (Taken::Fail(e), used),
            }
            if record_wanted(self.rx.get(at..).unwrap_or_default()) == 0 {
                at = self.rx.len();
            }
        }
        (Taken::More, used)
    }

    fn seen(&mut self, at: usize) -> Result<Seen, Error> {
        let rec = self.rx.get(at..).unwrap_or_default();
        if rec.len() < HEADER_LEN {
            return Ok(Seen::More);
        }
        let header = Header::read(rec);
        let len = usize::from(header.len);
        let handshake = header.content_type == ContentType::Handshake.code();
        let ccs = header.content_type == ContentType::ChangeCipherSpec.code();
        let alert = header.content_type == ContentType::Alert.code();
        if !(handshake || ccs || alert) || len > MAX_PLAINTEXT {
            return Ok(Seen::Decide(Version::Tls13));
        }
        if rec.len() < HEADER_LEN + len {
            return Ok(Seen::More);
        }
        let fragment = rec.get(HEADER_LEN..).unwrap_or_default();
        if fragment.is_empty() && handshake {
            self.empty += 1;
            if self.empty > MAX_EMPTY_RECORDS {
                return Err(Error::Bound(
                    AlertDescription::UnexpectedMessage,
                    Bound::EmptyRecords,
                ));
            }
            return Ok(Seen::More);
        }
        self.empty = 0;
        if alert {
            return alert_before_hello(!self.hs.is_empty(), fragment);
        }
        if ccs {
            if !self.hs.is_empty() {
                return Err(Error::Local(
                    AlertDescription::UnexpectedMessage,
                    Reason::ChangeCipherSpec,
                ));
            }
            self.ccs += 1;
            let valid = fragment == [1] && self.ccs <= MAX_CHANGE_CIPHER_SPEC;
            return Ok(if valid {
                Seen::More
            } else {
                Seen::Decide(Version::Tls13)
            });
        }
        if self.hs.len() + fragment.len() > MAX_HANDSHAKE_MESSAGE + 4 {
            return Ok(Seen::Decide(Version::Tls13));
        }
        self.hs.extend_from_slice(fragment);
        server_hello(&self.hs)
    }
}

fn server_hello(hs: &[u8]) -> Result<Seen, Error> {
    let Some(msg) = first_message(hs)? else {
        return Ok(Seen::More);
    };
    let t = msg.first().copied().unwrap_or_default();
    if t != messages::handshake_type::SERVER_HELLO {
        return Ok(Seen::Decide(Version::Tls13));
    }
    let whole = msg.len() == hs.len();
    let v = peek_version(msg.get(4..).unwrap_or_default());
    match v {
        Version::Retry if !whole => Err(Error::Local(
            AlertDescription::UnexpectedMessage,
            Reason::SplitAcrossKeyChange,
        )),
        _ => Ok(Seen::Decide(v)),
    }
}
