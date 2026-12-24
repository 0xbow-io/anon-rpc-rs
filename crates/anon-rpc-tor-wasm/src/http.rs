use alloc::boxed::Box;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::net::IpAddr;

use anon_rpc_tor::client::date_time;
use anon_rpc_tor::kind::Kind;
use http1::{
    ACCEPT_ENCODING, AwaitingHead, Body, BodyError, BodyReader, CodingError, DECODED_PER_WIRE_MAX,
    DECODED_STEP_BYTES_MAX, GZIP, Gunzip, HEAD_BYTES_MAX, HeadError, HeadRead, RequestError,
};
use tls_client::roots::Roots;
use tls_client::{
    CipherSuite, Client as TlsClient, Config as TlsConfig, Error as TlsError, NamedGroup,
    ServerName,
};

use crate::known::{OriginMemo, Trust};
use crate::provider::Provider;

pub const REQUEST_BODY_LEN_MAX: usize = 512 << 10;
pub const REQUEST_HEADER_BYTES_MAX: usize = 64 << 10;
pub const HOST_LEN_MAX: usize = 255;
pub const INTERIMS_MAX: u8 = 8;
pub const READ_CHUNK_LEN: usize = 16_384;
pub const SMALL_READ_LEN: usize = 4_096;
pub const PUMP_ROUNDS_MAX: usize = 4_096;
pub const PLAIN_IN_LEN_MAX: usize = HEAD_BYTES_MAX + 4 * READ_CHUNK_LEN;
pub const RESPONSE_HEADERS_MAX: usize = http1::HEADERS_MAX;
pub const HANDSHAKE_STALL_MS: u64 = 30_000;
pub const DEFLATE_DECODED_PER_WIRE_MAX: u64 = 1_032;
pub const GZIP_MEMBER_BYTES_MIN: u64 = 18;
// Bound: a body piece is at most `PLAIN_IN_LEN_MAX` bytes and deflate decodes a byte to at most 1,032. A step that keeps input either writes a whole `DECODED_STEP_BYTES_MAX` or ends a member, and a member takes at least 18 bytes.
pub const GUNZIP_STEPS_MAX: u64 = PLAIN_IN_LEN_MAX as u64 * DEFLATE_DECODED_PER_WIRE_MAX
    / DECODED_STEP_BYTES_MAX as u64
    + PLAIN_IN_LEN_MAX as u64 / GZIP_MEMBER_BYTES_MIN
    + 2;

#[cfg(target_arch = "wasm32")]
const FIELD_PREFIXES_LEN: usize = 6;
const ALPN_HTTP1: &[&[u8]] = &[b"http/1.1"];
const ALPN_BOTH: &[&[u8]] = &[ALPN_H2, b"http/1.1"];
const ALPN_H2: &[u8] = b"h2";
const METHODS_WITH_BODY: [&str; 3] = ["POST", "PUT", "PATCH"];
const DROPPED_WHEN_DECODED: [&str; 2] = ["content-encoding", "content-length"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    Http,
    Https,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub method: String,
    pub scheme: Scheme,
    pub host: String,
    pub port: u16,
    pub authority: String,
    pub target: String,
    pub headers: Vec<(String, Vec<u8>)>,
    pub body: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FetchError {
    BadHost,
    BadHeaders,
    BodyTooLarge,
    HeadersTooLarge,
    Request(RequestError),
    NoRoots,
    Tls(TlsError),
    Stalled,
    HandshakeTimeout,
    Head(HeadError),
    Body(BodyError),
    TooManyInterims,
    ResponseTooLarge,
    Gunzip(CodingError),
    ClosedEarly,
    Tor(Kind),
    Lost(Kind),
    Busy,
    Unavailable,
    Http2(http2::Violation),
    Stream(http2::StreamError),
    Reset(u32),
    Silent,
}

impl FetchError {
    pub fn code(self) -> &'static str {
        match self {
            Self::BadHost | Self::BadHeaders | Self::Request(_) => "bad-request",
            Self::BodyTooLarge
            | Self::HeadersTooLarge
            | Self::ResponseTooLarge
            | Self::Gunzip(CodingError::TooLarge) => "too-large",
            Self::Tls(_)
            | Self::Head(_)
            | Self::Body(_)
            | Self::TooManyInterims
            | Self::Gunzip(CodingError::Corrupt(_) | CodingError::Truncated)
            | Self::Stalled
            | Self::Http2(_)
            | Self::Stream(_) => "protocol-error",
            Self::ClosedEarly
            | Self::Tor(_)
            | Self::Lost(_)
            | Self::Unavailable
            | Self::Reset(_) => "network-error",
            Self::HandshakeTimeout | Self::Silent => "timeout",
            Self::Busy => "queue-full",
            Self::NoRoots => "internal-error",
        }
    }

    pub fn tor_kind(self) -> Option<&'static str> {
        match self {
            Self::Tor(kind) => Some(kind.name()),
            Self::HandshakeTimeout => Some(Kind::RemoteNetworkTimeout.name()),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Write(Vec<u8>),
    Secured {
        h2: bool,
    },
    Head {
        status: u16,
        headers: Vec<(String, Vec<u8>)>,
    },
    Body(Vec<u8>),
    Done,
    Failed(FetchError),
}

pub(crate) type Tls = TlsClient<'static, Provider, Trust>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Offer {
    Http1,
    Both,
}

impl Offer {
    fn alpn(self) -> &'static [&'static [u8]] {
        match self {
            Offer::Http1 => ALPN_HTTP1,
            Offer::Both => ALPN_BOTH,
        }
    }
}

pub(crate) struct Unbuilt {
    roots: Arc<Roots>,
    memo: OriginMemo,
    host: String,
    wall_s: u64,
}

pub(crate) enum Wire {
    Plain,
    Tls(Box<Tls>),
    Unbuilt(Box<Unbuilt>),
}

enum Phase {
    Opening,
    Handshaking,
    Upgraded,
    Head { reader: AwaitingHead, interims: u8 },
    Body(BodyReader),
    Done,
}

enum Coding {
    Left,
    Asked,
    Decoding(Box<Gunzip>),
}

pub(crate) struct Exchange {
    provider: &'static Provider,
    wire: Wire,
    request: Vec<u8>,
    coding: Coding,
    reader: AwaitingHead,
    phase: Phase,
    plain_in: Vec<u8>,
    resumed: bool,
    connected: bool,
    reusable: bool,
    stall_at_ms: Option<u64>,
}

pub(crate) fn check(request: &Request) -> Result<(), FetchError> {
    if request.host.is_empty() || request.host.len() > HOST_LEN_MAX || request.port == 0 {
        return Err(FetchError::BadHost);
    }
    if request.body.len() > REQUEST_BODY_LEN_MAX {
        return Err(FetchError::BodyTooLarge);
    }
    let header_bytes: usize = request
        .headers
        .iter()
        .filter(|(name, _)| !http1::set_by_client(name))
        .map(|(name, value)| name.len() + value.len())
        .sum();
    if header_bytes > REQUEST_HEADER_BYTES_MAX {
        return Err(FetchError::HeadersTooLarge);
    }
    Ok(())
}

fn request_bytes(request: &Request) -> Result<(Vec<u8>, bool), FetchError> {
    if request.body.len() > REQUEST_BODY_LEN_MAX {
        return Err(FetchError::BodyTooLarge);
    }
    let kept: Vec<(&str, &[u8])> = request
        .headers
        .iter()
        .filter(|(name, _)| !http1::set_by_client(name))
        .map(|(name, value)| (name.as_str(), value.as_slice()))
        .collect();
    let header_bytes: usize = kept
        .iter()
        .map(|(name, value)| name.len() + value.len())
        .sum();
    if header_bytes > REQUEST_HEADER_BYTES_MAX {
        return Err(FetchError::HeadersTooLarge);
    }
    let length = alloc::format!("{}", request.body.len());
    let mut headers: Vec<(&str, &[u8])> = Vec::new();
    headers.push(("Host", request.authority.as_bytes()));
    headers.extend(kept);
    let method = request.method.as_str();
    if !request.body.is_empty() || METHODS_WITH_BODY.contains(&method) {
        headers.push(("Content-Length", length.as_bytes()));
    }
    let open = http1::offers_gzip(request.headers.iter().map(|(name, _)| name.as_str()));
    let gzip = open || sim_canary!("gzip-asked-over-caller-coding");
    if gzip {
        headers.push((ACCEPT_ENCODING, GZIP));
    }
    let mut out = Vec::new();
    http1::write_request_head(&mut out, method, &request.target, &headers)
        .map_err(FetchError::Request)?;
    out.extend_from_slice(&request.body);
    Ok((out, gzip))
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "the TLS clients borrow the provider for the life of the bundle"
)]
fn tls(unbuilt: Unbuilt, provider: &'static Provider, offer: Offer) -> Result<Tls, FetchError> {
    let Unbuilt {
        roots,
        memo,
        host,
        wall_s,
    } = unbuilt;
    let ip = host.parse::<IpAddr>().ok();
    let octets = match ip {
        Some(IpAddr::V4(v4)) => v4.octets().to_vec(),
        Some(IpAddr::V6(v6)) => v6.octets().to_vec(),
        None => host.into_bytes(),
    };
    let server = match ip {
        Some(_) => ServerName::Ip(&octets),
        None => ServerName::Dns(&octets),
    };
    let config = TlsConfig {
        cipher_suites: &CipherSuite::DEFAULT,
        groups: &NamedGroup::DEFAULT,
        key_shares: &NamedGroup::DEFAULT_SHARES,
        alpn: offer.alpn(),
        verifier: Trust::new(roots, memo),
        time: date_time(wall_s),
    };
    TlsClient::new(provider, config, server, None).map_err(FetchError::Tls)
}

impl Exchange {
    #[expect(
        clippy::trivially_copy_pass_by_ref,
        reason = "the TLS clients borrow the provider for the life of the bundle"
    )]
    pub(crate) fn new(
        request: &Request,
        provider: &'static Provider,
        trust: Option<(&Arc<Roots>, OriginMemo)>,
        wall_s: u64,
    ) -> Result<Self, FetchError> {
        if request.host.is_empty() || request.host.len() > HOST_LEN_MAX || request.port == 0 {
            return Err(FetchError::BadHost);
        }
        let (bytes, gzip) = request_bytes(request)?;
        let wire = match (request.scheme, trust) {
            (Scheme::Http, _) => Wire::Plain,
            (Scheme::Https, None) => return Err(FetchError::NoRoots),
            (Scheme::Https, Some((roots, memo))) => Wire::Unbuilt(Box::new(Unbuilt {
                roots: Arc::clone(roots),
                memo,
                host: request.host.clone(),
                wall_s,
            })),
        };
        Ok(Self {
            provider,
            wire,
            request: bytes,
            coding: if gzip { Coding::Asked } else { Coding::Left },
            reader: AwaitingHead::for_method(&request.method),
            phase: Phase::Opening,
            plain_in: Vec::new(),
            resumed: false,
            connected: false,
            reusable: false,
            stall_at_ms: None,
        })
    }

    #[expect(
        clippy::trivially_copy_pass_by_ref,
        reason = "the TLS clients borrow the provider for the life of the bundle"
    )]
    pub(crate) fn resume(
        wire: Wire,
        request: &Request,
        provider: &'static Provider,
    ) -> Result<Self, FetchError> {
        let (bytes, gzip) = request_bytes(request)?;
        Ok(Self {
            provider,
            wire,
            request: bytes,
            coding: if gzip { Coding::Asked } else { Coding::Left },
            reader: AwaitingHead::for_method(&request.method),
            phase: Phase::Opening,
            plain_in: Vec::new(),
            resumed: true,
            connected: true,
            reusable: false,
            stall_at_ms: None,
        })
    }

    pub(crate) fn into_idle(self) -> Option<Wire> {
        let idle = matches!(self.phase, Phase::Done) && self.reusable && self.plain_in.is_empty();
        let mut wire = (idle || sim_canary!("http-reuse-unended")).then_some(self.wire)?;
        if let Wire::Tls(tls) = &mut wire
            && !sim_canary!("wasm-idle-keeps-buffers")
        {
            tls.release_buffers();
        }
        Some(wire)
    }

    pub(crate) fn into_h2(self) -> Option<(Box<Tls>, Vec<u8>)> {
        match (self.phase, self.wire) {
            (Phase::Upgraded, Wire::Tls(tls)) => Some((tls, self.plain_in)),
            _ => None,
        }
    }

    pub(crate) fn start(&mut self, offer: Offer, out: &mut Vec<Step>) {
        if !matches!(self.phase, Phase::Opening) {
            return;
        }
        if matches!(self.wire, Wire::Unbuilt(_))
            && let Wire::Unbuilt(unbuilt) = core::mem::replace(&mut self.wire, Wire::Plain)
        {
            match tls(*unbuilt, self.provider, offer) {
                Ok(client) => self.wire = Wire::Tls(Box::new(client)),
                Err(error) => {
                    self.phase = Phase::Done;
                    return out.push(Step::Failed(error));
                }
            }
        }
        match &mut self.wire {
            Wire::Plain => {
                out.push(Step::Write(core::mem::take(&mut self.request)));
                self.phase = Phase::Head {
                    reader: self.reader,
                    interims: 0,
                };
            }
            Wire::Tls(tls) if self.resumed => {
                assert!(tls.is_connected(), "a resumed session is secured");
                out.push(Step::Secured { h2: false });
                let request = core::mem::take(&mut self.request);
                if let Err(error) = tls_write(tls, &request, out) {
                    self.phase = Phase::Done;
                    return out.push(Step::Failed(error));
                }
                self.phase = Phase::Head {
                    reader: self.reader,
                    interims: 0,
                };
            }
            Wire::Tls(tls) => {
                flush(tls, out);
                self.phase = Phase::Handshaking;
            }
            Wire::Unbuilt(_) => {}
        }
    }

    pub(crate) fn receive(&mut self, bytes: &[u8], out: &mut Vec<Step>) {
        if matches!(self.phase, Phase::Done | Phase::Opening | Phase::Upgraded) {
            return;
        }
        let result = self
            .take_in(bytes, out)
            .and_then(|()| self.read_response(out));
        if let Err(error) = result {
            self.phase = Phase::Done;
            out.push(Step::Failed(error));
        }
    }

    pub(crate) fn connected(&mut self, now_ms: u64) {
        self.connected = true;
        let handshaking = matches!(self.wire, Wire::Tls(_) | Wire::Unbuilt(_)) && !self.resumed;
        if handshaking && self.stall_at_ms.is_none() && !sim_canary!("tls-stall-unbounded") {
            self.stall_at_ms = Some(now_ms.saturating_add(HANDSHAKE_STALL_MS));
        }
    }

    pub(crate) fn stall_at_ms(&self) -> Option<u64> {
        let handshaking = matches!(self.phase, Phase::Opening | Phase::Handshaking);
        self.stall_at_ms.filter(|_| handshaking)
    }

    pub(crate) fn expire(&mut self, now_ms: u64, out: &mut Vec<Step>) {
        if self.stall_at_ms().is_some_and(|at_ms| now_ms >= at_ms) {
            self.phase = Phase::Done;
            out.push(Step::Failed(FetchError::HandshakeTimeout));
        }
    }

    pub(crate) fn closed(&mut self, kind: Option<Kind>, out: &mut Vec<Step>) {
        let phase = core::mem::replace(&mut self.phase, Phase::Done);
        let unsent = matches!(phase, Phase::Opening | Phase::Handshaking) && !self.connected;
        let error = match (phase, kind) {
            (Phase::Done, _) => return,
            (Phase::Body(reader), None) => match reader.close() {
                Ok(_) => return self.done(false, out),
                Err(_) if sim_canary!("http-truncated-ok") => return out.push(Step::Done),
                Err(error) => FetchError::Body(error),
            },
            (_, Some(kind)) if unsent => FetchError::Tor(kind),
            (_, Some(kind)) => FetchError::Lost(kind),
            (_, None) => FetchError::ClosedEarly,
        };
        out.push(Step::Failed(error));
    }

    pub(crate) fn fail(&mut self, error: FetchError, out: &mut Vec<Step>) {
        if !matches!(self.phase, Phase::Done) {
            self.phase = Phase::Done;
            out.push(Step::Failed(error));
        }
    }

    fn take_in(&mut self, bytes: &[u8], out: &mut Vec<Step>) -> Result<(), FetchError> {
        let Wire::Tls(tls) = &mut self.wire else {
            return push_plain(&mut self.plain_in, bytes);
        };
        if matches!(self.phase, Phase::Upgraded) {
            return Ok(());
        }
        tls_input(tls, bytes, &mut self.plain_in)?;
        if matches!(self.phase, Phase::Handshaking) && tls.is_connected() {
            let h2 = tls.alpn_protocol() == Some(ALPN_H2);
            out.push(Step::Secured { h2 });
            if h2 {
                self.request = Vec::new();
                self.phase = Phase::Upgraded;
                return Ok(());
            }
            tls_write(tls, &self.request, out)?;
            self.request = Vec::new();
            self.phase = Phase::Head {
                reader: self.reader,
                interims: 0,
            };
        }
        flush(tls, out);
        Ok(())
    }
}

impl Exchange {
    fn read_response(&mut self, out: &mut Vec<Step>) -> Result<(), FetchError> {
        // Bound: each pass reads one interim head, the final head, or the body; at most INTERIMS_MAX + 2 pass.
        for _ in 0..usize::from(INTERIMS_MAX) + 2 {
            match core::mem::replace(&mut self.phase, Phase::Done) {
                Phase::Head { reader, interims } => {
                    if !self.read_head(reader, interims, out)? {
                        return Ok(());
                    }
                }
                Phase::Body(reader) => return self.read_body(reader, out),
                phase => {
                    self.phase = phase;
                    return Ok(());
                }
            }
        }
        Err(FetchError::TooManyInterims)
    }

    fn read_head(
        &mut self,
        reader: AwaitingHead,
        interims: u8,
        out: &mut Vec<Step>,
    ) -> Result<bool, FetchError> {
        match reader.read(&self.plain_in).map_err(FetchError::Head)? {
            HeadRead::More(reader) => {
                self.phase = Phase::Head { reader, interims };
                Ok(false)
            }
            HeadRead::Interim { next, used_bytes } => {
                if interims >= INTERIMS_MAX && !sim_canary!("http-unbounded-interims") {
                    return Err(FetchError::TooManyInterims);
                }
                self.plain_in.drain(..used_bytes.min(self.plain_in.len()));
                self.phase = Phase::Head {
                    reader: next,
                    interims: interims.saturating_add(1),
                };
                Ok(true)
            }
            HeadRead::Final {
                head,
                body,
                used_bytes,
            } => {
                self.plain_in.drain(..used_bytes.min(self.plain_in.len()));
                let decodes = matches!(self.coding, Coding::Asked)
                    && matches!(body, Body::More(_))
                    && http1::is_gzip(head.values("content-encoding"));
                let dropped = decodes && !sim_canary!("gzip-keeps-length");
                let headers = head
                    .headers()
                    .filter(|(name, _)| !dropped || !DROPPED_WHEN_DECODED.contains(name))
                    .take(RESPONSE_HEADERS_MAX)
                    .map(|(name, value)| (String::from(name), value.to_vec()))
                    .collect();
                if decodes {
                    self.coding = Coding::Decoding(Box::new(Gunzip::new(decoded_per_wire_max())));
                }
                out.push(Step::Head {
                    status: head.status,
                    headers,
                });
                match body {
                    Body::Done(end) => self.done(end.keep_alive, out),
                    Body::More(reader) => self.phase = Phase::Body(reader),
                }
                Ok(true)
            }
        }
    }

    fn read_body(&mut self, reader: BodyReader, out: &mut Vec<Step>) -> Result<(), FetchError> {
        let mut data = Vec::new();
        let (body, used) = reader
            .read(&self.plain_in, &mut data)
            .map_err(FetchError::Body)?;
        self.plain_in.drain(..used.min(self.plain_in.len()));
        match &mut self.coding {
            Coding::Decoding(gunzip) => gunzip_body(gunzip, &data, out)?,
            Coding::Left | Coding::Asked if !data.is_empty() => out.push(Step::Body(data)),
            Coding::Left | Coding::Asked => {}
        }
        match body {
            Body::Done(end) => self.done(end.keep_alive, out),
            Body::More(reader) => self.phase = Phase::Body(reader),
        }
        Ok(())
    }

    fn done(&mut self, keep_alive: bool, out: &mut Vec<Step>) {
        self.phase = Phase::Done;
        let finished = match &self.coding {
            Coding::Decoding(gunzip) => gunzip.finish(),
            Coding::Left | Coding::Asked => Ok(()),
        };
        match finished {
            Err(CodingError::Truncated) if sim_canary!("gzip-truncated-ends-clean") => {}
            Err(error) => return out.push(Step::Failed(FetchError::Gunzip(error))),
            Ok(()) => {}
        }
        self.reusable = keep_alive;
        out.push(Step::Done);
    }
}

fn decoded_per_wire_max() -> u64 {
    if sim_canary!("gzip-bomb-unbounded") {
        u64::MAX
    } else {
        DECODED_PER_WIRE_MAX
    }
}

fn gunzip_body(gunzip: &mut Gunzip, data: &[u8], out: &mut Vec<Step>) -> Result<(), FetchError> {
    let mut input = data;
    for _ in 0..GUNZIP_STEPS_MAX {
        if input.is_empty() {
            return Ok(());
        }
        let mut decoded = Vec::new();
        gunzip
            .decode(&mut input, &mut decoded)
            .map_err(FetchError::Gunzip)?;
        if !decoded.is_empty() {
            out.push(Step::Body(decoded));
        }
    }
    Err(FetchError::ResponseTooLarge)
}

pub(crate) fn push_plain(plain_in: &mut Vec<u8>, bytes: &[u8]) -> Result<(), FetchError> {
    if plain_in.len() + bytes.len() > PLAIN_IN_LEN_MAX {
        return Err(FetchError::ResponseTooLarge);
    }
    plain_in.extend_from_slice(bytes);
    Ok(())
}

pub(crate) fn flush(tls: &mut Tls, out: &mut Vec<Step>) {
    let pending = tls.output();
    if !pending.is_empty() {
        let bytes = pending.to_vec();
        tls.consume_output(bytes.len());
        out.push(Step::Write(bytes));
    }
}

pub(crate) fn read_plain(tls: &mut Tls, plain_in: &mut Vec<u8>) -> Result<usize, FetchError> {
    if !tls.has_plaintext() {
        return tls
            .error()
            .map_or(Ok(0), |error| Err(FetchError::Tls(error)));
    }
    let mut small = [0u8; SMALL_READ_LEN];
    let read = tls.read(&mut small).map_err(FetchError::Tls)?;
    push_plain(plain_in, small.get(..read).unwrap_or_default())?;
    if read < SMALL_READ_LEN {
        return Ok(read);
    }
    let mut chunk = [0u8; READ_CHUNK_LEN];
    let mut total = read;
    // Bound: each pass drains up to READ_CHUNK_LEN of the record the client holds; PUMP_ROUNDS_MAX pass at most.
    for _ in 0..PUMP_ROUNDS_MAX {
        let read = tls.read(&mut chunk).map_err(FetchError::Tls)?;
        if read == 0 {
            return Ok(total);
        }
        push_plain(plain_in, chunk.get(..read).unwrap_or_default())?;
        total += read;
    }
    Err(FetchError::Stalled)
}

pub(crate) fn tls_input(
    tls: &mut Tls,
    bytes: &[u8],
    plain_in: &mut Vec<u8>,
) -> Result<(), FetchError> {
    let mut at = 0usize;
    // Bound: each pass takes input or drains plaintext; PUMP_ROUNDS_MAX pass at most.
    for _ in 0..PUMP_ROUNDS_MAX {
        let used = tls
            .input(bytes.get(at..).unwrap_or_default())
            .map_err(FetchError::Tls)?;
        at += used;
        let read = read_plain(tls, plain_in)?;
        if at >= bytes.len() {
            return Ok(());
        }
        if used == 0 && read == 0 {
            return Err(FetchError::Stalled);
        }
    }
    Err(FetchError::Stalled)
}

pub(crate) fn tls_write(
    tls: &mut Tls,
    bytes: &[u8],
    out: &mut Vec<Step>,
) -> Result<(), FetchError> {
    let mut at = 0usize;
    // Bound: each pass seals up to one record or flushes the output; PUMP_ROUNDS_MAX pass at most.
    for _ in 0..PUMP_ROUNDS_MAX {
        if at >= bytes.len() {
            return Ok(());
        }
        match tls.write(bytes.get(at..).unwrap_or_default()) {
            Ok(written) => at += written,
            Err(TlsError::BufferFull) => {}
            Err(error) => return Err(FetchError::Tls(error)),
        }
        flush(tls, out);
    }
    Err(FetchError::Stalled)
}

#[cfg(target_arch = "wasm32")]
pub(crate) fn decode_headers(blob: &[u8]) -> Result<Vec<(String, Vec<u8>)>, FetchError> {
    if blob.len() > REQUEST_HEADER_BYTES_MAX + http1::REQUEST_HEADERS_MAX * FIELD_PREFIXES_LEN {
        return Err(FetchError::HeadersTooLarge);
    }
    let mut headers = Vec::new();
    let mut rest = blob;
    // Bound: each pass takes one header line, and at most REQUEST_HEADERS_MAX pass.
    while !rest.is_empty() {
        if headers.len() >= http1::REQUEST_HEADERS_MAX {
            return Err(FetchError::HeadersTooLarge);
        }
        let (name_len, tail) = rest
            .split_first_chunk::<2>()
            .ok_or(FetchError::BadHeaders)?;
        let (name, tail) = tail
            .split_at_checked(usize::from(u16::from_le_bytes(*name_len)))
            .ok_or(FetchError::BadHeaders)?;
        let (value_len, tail) = tail
            .split_first_chunk::<4>()
            .ok_or(FetchError::BadHeaders)?;
        let value_len =
            usize::try_from(u32::from_le_bytes(*value_len)).map_err(|_| FetchError::BadHeaders)?;
        let (value, tail) = tail
            .split_at_checked(value_len)
            .ok_or(FetchError::BadHeaders)?;
        let name = core::str::from_utf8(name).map_err(|_| FetchError::BadHeaders)?;
        headers.push((String::from(name), value.to_vec()));
        rest = tail;
    }
    Ok(headers)
}
