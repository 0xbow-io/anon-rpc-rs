use crate::checks;
use crate::codec::{Overflow, Reader, Writer};
use crate::error::{AlertDescription, Bound, Error, Reason};

pub mod handshake_type {
    pub const CLIENT_HELLO: u8 = 1;
    pub const SERVER_HELLO: u8 = 2;
    pub const NEW_SESSION_TICKET: u8 = 4;
    pub const END_OF_EARLY_DATA: u8 = 5;
    pub const ENCRYPTED_EXTENSIONS: u8 = 8;
    pub const CERTIFICATE: u8 = 11;
    pub const CERTIFICATE_REQUEST: u8 = 13;
    pub const CERTIFICATE_VERIFY: u8 = 15;
    pub const FINISHED: u8 = 20;
    pub const KEY_UPDATE: u8 = 24;
}

pub mod extension_type {
    pub const SERVER_NAME: u16 = 0;
    pub const MAX_FRAGMENT_LENGTH: u16 = 1;
    pub const STATUS_REQUEST: u16 = 5;
    pub const SUPPORTED_GROUPS: u16 = 10;
    pub const SIGNATURE_ALGORITHMS: u16 = 13;
    pub const USE_SRTP: u16 = 14;
    pub const HEARTBEAT: u16 = 15;
    pub const ALPN: u16 = 16;
    pub const SIGNED_CERTIFICATE_TIMESTAMP: u16 = 18;
    pub const CLIENT_CERTIFICATE_TYPE: u16 = 19;
    pub const SERVER_CERTIFICATE_TYPE: u16 = 20;
    pub const PADDING: u16 = 21;
    pub const PRE_SHARED_KEY: u16 = 41;
    pub const EARLY_DATA: u16 = 42;
    pub const SUPPORTED_VERSIONS: u16 = 43;
    pub const COOKIE: u16 = 44;
    pub const PSK_KEY_EXCHANGE_MODES: u16 = 45;
    pub const CERTIFICATE_AUTHORITIES: u16 = 47;
    pub const OID_FILTERS: u16 = 48;
    pub const POST_HANDSHAKE_AUTH: u16 = 49;
    pub const SIGNATURE_ALGORITHMS_CERT: u16 = 50;
    pub const KEY_SHARE: u16 = 51;
}

pub const MAX_HANDSHAKE_MESSAGE: usize = 0xffff;
pub const MAX_CERTIFICATES: usize = 17;
pub const MAX_EXTENSIONS: usize = 32;
pub const TLS13: u16 = 0x0304;
pub const TLS12: u16 = 0x0303;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MessageKind {
    ClientHello,
    ServerHello,
    HelloRetryRequest,
    EncryptedExtensions,
    CertificateRequest,
    Certificate,
    NewSessionTicket,
}

pub fn allowed_in(t: u16, kind: MessageKind) -> Option<bool> {
    use MessageKind as K;
    use extension_type as E;
    let kinds: &[K] = match t {
        E::SERVER_NAME
        | E::MAX_FRAGMENT_LENGTH
        | E::SUPPORTED_GROUPS
        | E::USE_SRTP
        | E::HEARTBEAT
        | E::ALPN
        | E::CLIENT_CERTIFICATE_TYPE
        | E::SERVER_CERTIFICATE_TYPE => &[K::ClientHello, K::EncryptedExtensions],
        E::STATUS_REQUEST | E::SIGNED_CERTIFICATE_TIMESTAMP => {
            &[K::ClientHello, K::CertificateRequest, K::Certificate]
        }
        E::SIGNATURE_ALGORITHMS | E::CERTIFICATE_AUTHORITIES | E::SIGNATURE_ALGORITHMS_CERT => {
            &[K::ClientHello, K::CertificateRequest]
        }
        E::PADDING | E::PSK_KEY_EXCHANGE_MODES | E::POST_HANDSHAKE_AUTH => &[K::ClientHello],
        E::KEY_SHARE | E::SUPPORTED_VERSIONS => {
            &[K::ClientHello, K::ServerHello, K::HelloRetryRequest]
        }
        E::PRE_SHARED_KEY => &[K::ClientHello, K::ServerHello],
        E::EARLY_DATA => &[K::ClientHello, K::EncryptedExtensions, K::NewSessionTicket],
        E::COOKIE => &[K::ClientHello, K::HelloRetryRequest],
        E::OID_FILTERS => &[K::CertificateRequest],
        _ => return None,
    };
    Some(kinds.contains(&kind))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Extension {
    kind: u16,
    start: usize,
    len: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct Extensions<'a> {
    block: &'a [u8],
    items: [Extension; MAX_EXTENSIONS],
    len: usize,
}

impl<'a> Extensions<'a> {
    pub fn len(self) -> usize {
        self.len
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `all_offered_spec` proves every index in range"
    )]
    pub fn kind(self, i: usize) -> u16 {
        self.items[i].kind
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `find_spec` proves every index in range"
    )]
    pub fn find(self, t: u16) -> Option<&'a [u8]> {
        let mut i = 0;
        // Bound: one pass per stored extension, at most the array's length.
        while i < self.len && self.items[i].kind != t {
            i += 1;
        }
        if i < self.len {
            let e = self.items[i];
            Some(&self.block[e.start..e.start + e.len])
        } else {
            None
        }
    }
}

fn check_extension_data(kind: MessageKind, t: u16, data: &[u8]) -> Result<(), Error> {
    use extension_type as E;
    if kind == MessageKind::ClientHello {
        return Ok(());
    }
    let mut r = Reader::new(data);
    match t {
        E::SUPPORTED_GROUPS => u16_vector(&mut r, 2, 0xffff)?,
        E::SIGNATURE_ALGORITHMS | E::SIGNATURE_ALGORITHMS_CERT => u16_vector(&mut r, 2, 0xfffe)?,
        E::ALPN => {
            let n = protocol_count(r.vector(2, 2, 0xffff)?)?;
            if kind == MessageKind::EncryptedExtensions && n != 1 {
                return Err(Error::illegal(Reason::ApplicationProtocol));
            }
        }
        E::KEY_SHARE => {
            if kind == MessageKind::HelloRetryRequest {
                r.u16()?;
            } else {
                r.u16()?;
                r.vector(2, 1, 0xffff)?;
            }
        }
        E::SUPPORTED_VERSIONS | E::PRE_SHARED_KEY => {
            r.u16()?;
        }
        E::COOKIE => {
            r.vector(2, 1, 0xffff)?;
        }
        E::EARLY_DATA if kind == MessageKind::NewSessionTicket => {
            r.uint(4)?;
        }
        E::PSK_KEY_EXCHANGE_MODES => {
            r.vector(1, 1, 255)?;
        }
        E::SERVER_NAME | E::EARLY_DATA => {}
        _ => return Ok(()),
    }
    r.finish()
}

fn protocol_count(list: &[u8]) -> Result<usize, Error> {
    let mut lr = Reader::new(list);
    let mut n = 0;
    let mut failed = None;
    // Bound: each pass consumes at least two octets of a list of at most 65535.
    while failed.is_none() && !lr.is_empty() {
        match lr.vector(1, 1, 255) {
            Ok(_) => n += 1,
            Err(e) => failed = Some(e),
        }
    }
    match failed {
        Some(e) => Err(e),
        None => Ok(n),
    }
}

fn u16_vector(r: &mut Reader<'_>, min: usize, max: usize) -> Result<(), Error> {
    let v = r.vector(2, min, max)?;
    if v.len() % 2 != 0 {
        return Err(Error::decode());
    }
    Ok(())
}

pub fn decode_extensions<'a>(
    r: &mut Reader<'a>,
    kind: MessageKind,
    floor: usize,
    ceiling: usize,
) -> Result<Extensions<'a>, Error> {
    let block = r.vector(2, floor, ceiling)?;
    let mut br = Reader::new(block);
    let mut out = Extensions {
        block,
        items: [Extension {
            kind: 0,
            start: 0,
            len: 0,
        }; MAX_EXTENSIONS],
        len: 0,
    };
    let mut repeated = false;
    let mut failed = None;
    // Bound: each pass consumes at least four octets of a block of at most 65535.
    while failed.is_none() && !br.is_empty() {
        match decode_extension(&mut br, kind, &mut out) {
            Ok(again) => repeated |= again,
            Err(e) => failed = Some(e),
        }
    }
    if let Some(e) = failed {
        return Err(e);
    }
    if repeated {
        return Err(Error::illegal(Reason::DuplicateExtension));
    }
    Ok(out)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_extension_spec` proves every index in range"
)]
fn decode_extension<'a>(
    br: &mut Reader<'a>,
    kind: MessageKind,
    out: &mut Extensions<'a>,
) -> Result<bool, Error> {
    let t = br.u16()?;
    let data = br.vector(2, 0, 0xffff)?;
    if allowed_in(t, kind) == Some(false) {
        return Err(Error::illegal(Reason::UnofferedExtension));
    }
    check_extension_data(kind, t, data)?;
    let repeated = out.find(t).is_some();
    if out.len == MAX_EXTENSIONS {
        return Err(Error::Bound(
            AlertDescription::UnsupportedExtension,
            Bound::Extensions,
        ));
    }
    out.items[out.len] = Extension {
        kind: t,
        start: br.position() - data.len(),
        len: data.len(),
    };
    out.len += 1;
    Ok(repeated)
}

#[derive(Clone, Copy, Debug)]
pub struct ServerHello<'a> {
    pub legacy_version: u16,
    pub random: &'a [u8],
    pub session_id_echo: &'a [u8],
    pub cipher_suite: u16,
    pub compression: u8,
    pub retry: bool,
    pub extensions: Extensions<'a>,
}

pub fn decode_server_hello(body: &[u8]) -> Result<ServerHello<'_>, Error> {
    let mut r = Reader::new(body);
    let legacy_version = r.u16()?;
    let random = r.take(32)?;
    let session_id_echo = r.vector(1, 0, 32)?;
    let cipher_suite = r.u16()?;
    let compression = r.u8()?;
    let retry = random == crate::transcript::HELLO_RETRY_REQUEST_RANDOM;
    let kind = if retry {
        MessageKind::HelloRetryRequest
    } else {
        MessageKind::ServerHello
    };
    let extensions = decode_extensions(&mut r, kind, 6, 0xffff)?;
    r.finish()?;
    Ok(ServerHello {
        legacy_version,
        random,
        session_id_echo,
        cipher_suite,
        compression,
        retry,
        extensions,
    })
}

pub fn decode_encrypted_extensions(body: &[u8]) -> Result<Extensions<'_>, Error> {
    let mut r = Reader::new(body);
    let e = decode_extensions(&mut r, MessageKind::EncryptedExtensions, 0, 0xffff)?;
    r.finish()?;
    Ok(e)
}

#[derive(Clone, Copy, Debug)]
pub struct CertificateRequest<'a> {
    pub context: &'a [u8],
    pub extensions: Extensions<'a>,
}

pub fn decode_certificate_request(body: &[u8]) -> Result<CertificateRequest<'_>, Error> {
    let mut r = Reader::new(body);
    let context = r.vector(1, 0, 255)?;
    let extensions = decode_extensions(&mut r, MessageKind::CertificateRequest, 0, 0xffff)?;
    r.finish()?;
    Ok(CertificateRequest {
        context,
        extensions,
    })
}

#[derive(Clone, Copy, Debug)]
pub struct Spans {
    at: [(usize, usize); MAX_CERTIFICATES],
    len: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct Chain<'a> {
    body: &'a [u8],
    spans: Spans,
}

impl<'a> Chain<'a> {
    pub(crate) fn new(body: &'a [u8], spans: &Spans) -> Self {
        Self {
            body,
            spans: *spans,
        }
    }

    pub fn len(&self) -> usize {
        self.spans.len
    }

    pub fn is_empty(&self) -> bool {
        self.spans.len == 0
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `cert_spec` proves every index in range"
    )]
    pub fn cert(&self, i: usize) -> &'a [u8] {
        let (start, len) = self.spans.at[i];
        &self.body[start..start + len]
    }

    pub(crate) fn spans(&self) -> Spans {
        self.spans
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Certificate<'a> {
    pub context: &'a [u8],
    pub chain: Chain<'a>,
    pub unoffered_extension: bool,
}

pub fn decode_certificate<'a>(body: &'a [u8], offered: &[u16]) -> Result<Certificate<'a>, Error> {
    let mut r = Reader::new(body);
    let context = r.vector(1, 0, 255)?;
    let list = r.vector(3, 0, 0x00ff_ffff)?;
    let list_at = r.position() - list.len();
    let mut lr = Reader::new(list);
    let mut spans = Spans {
        at: [(0, 0); MAX_CERTIFICATES],
        len: 0,
    };
    let mut unoffered_extension = false;
    let mut failed = None;
    // Bound: each pass consumes at least six octets of a list of at most 2^24 - 1.
    while failed.is_none() && !lr.is_empty() {
        match decode_certificate_entry(&mut lr, list_at, &mut spans, offered) {
            Ok(unoffered) => unoffered_extension |= unoffered,
            Err(e) => failed = Some(e),
        }
    }
    if let Some(e) = failed {
        return Err(e);
    }
    r.finish()?;
    Ok(Certificate {
        context,
        chain: Chain { body, spans },
        unoffered_extension,
    })
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_certificate_entry_spec` proves every index in range"
)]
fn decode_certificate_entry(
    lr: &mut Reader<'_>,
    list_at: usize,
    spans: &mut Spans,
    offered: &[u16],
) -> Result<bool, Error> {
    let cert = lr.vector(3, 1, 0x00ff_ffff)?;
    let start = list_at + lr.position() - cert.len();
    let ext = decode_extensions(lr, MessageKind::Certificate, 0, 0xffff)?;
    if spans.len == MAX_CERTIFICATES {
        return Err(Error::Bound(
            AlertDescription::BadCertificate,
            Bound::Certificates,
        ));
    }
    spans.at[spans.len] = (start, cert.len());
    spans.len += 1;
    Ok(!checks::all_offered(offered, ext, false))
}

#[derive(Clone, Copy, Debug)]
pub struct CertificateVerify<'a> {
    pub scheme: u16,
    pub signature: &'a [u8],
}

pub fn decode_certificate_verify(body: &[u8]) -> Result<CertificateVerify<'_>, Error> {
    let mut r = Reader::new(body);
    let scheme = r.u16()?;
    let signature = r.vector(2, 0, 0xffff)?;
    r.finish()?;
    Ok(CertificateVerify { scheme, signature })
}

pub fn decode_finished(body: &[u8], hash_len: usize) -> Result<&[u8], Error> {
    let mut r = Reader::new(body);
    let v = r.take(hash_len)?;
    r.finish()?;
    Ok(v)
}

pub fn decode_key_update(body: &[u8]) -> Result<bool, Error> {
    let mut r = Reader::new(body);
    let v = r.u8()?;
    if v > 1 {
        return Err(Error::illegal(Reason::KeyUpdateRequest));
    }
    r.finish()?;
    Ok(v == 1)
}

#[derive(Clone, Copy, Debug)]
pub struct KeyShareEntry<'a> {
    pub group: u16,
    pub key_exchange: &'a [u8],
}

pub(crate) trait Entry {
    fn write(&self, w: &mut Writer<'_>) -> Result<(), Overflow>;
    fn written_len(&self) -> usize;
}

impl Entry for KeyShareEntry<'_> {
    fn write(&self, w: &mut Writer<'_>) -> Result<(), Overflow> {
        w.u16(self.group)?;
        w.vector(2, self.key_exchange)
    }

    fn written_len(&self) -> usize {
        4 + self.key_exchange.len()
    }
}

impl Entry for &[u8] {
    fn write(&self, w: &mut Writer<'_>) -> Result<(), Overflow> {
        w.vector(1, self)
    }

    fn written_len(&self) -> usize {
        1 + self.len()
    }
}

impl Entry for u16 {
    fn write(&self, w: &mut Writer<'_>) -> Result<(), Overflow> {
        w.u16(*self)
    }

    fn written_len(&self) -> usize {
        2
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ClientHelloFields<'a> {
    pub random: &'a [u8; 32],
    pub session_id: &'a [u8; 32],
    pub cipher_suites: &'a [u16],
    pub server_name: Option<&'a [u8]>,
    pub groups: &'a [u16],
    pub key_shares: &'a [KeyShareEntry<'a>],
    pub signature_schemes: &'a [u16],
    pub alpn: &'a [&'a [u8]],
    pub cookie: Option<&'a [u8]>,
}

pub const MAX_OFFERED_EXTENSIONS: usize = 7;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `offered_spec` proves every index in range"
)]
pub fn offered_extensions(f: &ClientHelloFields<'_>) -> ([u16; MAX_OFFERED_EXTENSIONS], usize) {
    use extension_type as E;
    let mut out = [0; MAX_OFFERED_EXTENSIONS];
    let mut n = 0;
    if f.server_name.is_some() {
        out[n] = E::SERVER_NAME;
        n += 1;
    }
    out[n] = E::SUPPORTED_VERSIONS;
    out[n + 1] = E::SUPPORTED_GROUPS;
    out[n + 2] = E::KEY_SHARE;
    out[n + 3] = E::SIGNATURE_ALGORITHMS;
    n += 4;
    if !f.alpn.is_empty() {
        out[n] = E::ALPN;
        n += 1;
    }
    if f.cookie.is_some() {
        out[n] = E::COOKIE;
        n += 1;
    }
    (out, n)
}

const CLIENT_HELLO_FIXED: usize = 128;

pub(crate) fn client_hello_room(f: &ClientHelloFields<'_>) -> usize {
    CLIENT_HELLO_FIXED
        + optional_len(f.server_name)
        + entries_len(f.cipher_suites)
        + entries_len(f.groups)
        + entries_len(f.key_shares)
        + entries_len(f.signature_schemes)
        + entries_len(f.alpn)
        + optional_len(f.cookie)
}

fn optional_len(b: Option<&[u8]>) -> usize {
    match b {
        Some(b) => b.len(),
        None => 0,
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `entries_len_spec` proves every index in range"
)]
fn entries_len<T: Entry>(list: &[T]) -> usize {
    let mut n = 0;
    let mut i = 0;
    // Bound: one pass per entry.
    while i < list.len() {
        n += list[i].written_len();
        i += 1;
    }
    n
}

pub fn encode_client_hello(
    w: &mut Writer<'_>,
    f: &ClientHelloFields<'_>,
) -> Result<usize, Overflow> {
    w.u8(handshake_type::CLIENT_HELLO)?;
    let body = w.start_vector(3)?;
    w.u16(TLS12)?;
    w.bytes(f.random)?;
    w.vector(1, f.session_id)?;
    write_list(w, f.cipher_suites)?;
    w.vector(1, &[0])?;
    let exts = w.start_vector(2)?;
    let shares_at = write_extensions(w, f)?;
    w.end_vector(exts, 2)?;
    w.end_vector(body, 3)?;
    Ok(shares_at)
}

fn write_extensions(w: &mut Writer<'_>, f: &ClientHelloFields<'_>) -> Result<usize, Overflow> {
    use extension_type as E;
    write_server_name(w, f.server_name)?;
    w.u16(E::SUPPORTED_VERSIONS)?;
    w.u16(3)?;
    w.u8(2)?;
    w.u16(TLS13)?;
    write_list_extension(w, E::SUPPORTED_GROUPS, f.groups)?;
    let shares_at = write_list_extension(w, E::KEY_SHARE, f.key_shares)?;
    write_list_extension(w, E::SIGNATURE_ALGORITHMS, f.signature_schemes)?;
    if !f.alpn.is_empty() {
        write_list_extension(w, E::ALPN, f.alpn)?;
    }
    write_cookie(w, f.cookie)?;
    Ok(shares_at)
}

pub(crate) fn write_server_name(w: &mut Writer<'_>, name: Option<&[u8]>) -> Result<(), Overflow> {
    let Some(name) = name else { return Ok(()) };
    w.u16(extension_type::SERVER_NAME)?;
    let ext = w.start_vector(2)?;
    let list = w.start_vector(2)?;
    w.u8(0)?;
    w.vector(2, name)?;
    w.end_vector(list, 2)?;
    w.end_vector(ext, 2)
}

pub(crate) fn write_cookie(w: &mut Writer<'_>, cookie: Option<&[u8]>) -> Result<(), Overflow> {
    let Some(cookie) = cookie else { return Ok(()) };
    w.u16(extension_type::COOKIE)?;
    let ext = w.start_vector(2)?;
    w.vector(2, cookie)?;
    w.end_vector(ext, 2)
}

pub(crate) fn write_list_extension<T: Entry>(
    w: &mut Writer<'_>,
    t: u16,
    list: &[T],
) -> Result<usize, Overflow> {
    w.u16(t)?;
    let ext = w.start_vector(2)?;
    let at = write_list(w, list)?;
    w.end_vector(ext, 2)?;
    Ok(at)
}

fn write_list<T: Entry>(w: &mut Writer<'_>, list: &[T]) -> Result<usize, Overflow> {
    let start = w.start_vector(2)?;
    let at = w.len();
    write_entries(w, list)?;
    w.end_vector(start, 2)?;
    Ok(at)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `entries_spec` proves every index in range"
)]
pub(crate) fn write_entries<T: Entry>(w: &mut Writer<'_>, list: &[T]) -> Result<(), Overflow> {
    let mut i = 0;
    let mut res = Ok(());
    // Bound: one pass per entry.
    while res.is_ok() && i < list.len() {
        res = list[i].write(w);
        i += 1;
    }
    res
}
