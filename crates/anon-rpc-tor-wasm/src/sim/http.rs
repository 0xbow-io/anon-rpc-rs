use std::fmt::Write as _;
use std::format;
use std::string::{String, ToString};
use std::vec::Vec;

use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::rng::Drbg;
use http1::CodingError;
use http1::sim::{GzipPeer, GzipShape, gzip_peer};

use super::{Digest, Draw, Verdict, drbg};
use crate::coding::Decoder;
use crate::http::{Exchange, FetchError, INTERIMS_MAX, Offer, Request, Scheme, Step};
use crate::provider;

pub const HTTP_BODY_LEN_MAX: u64 = 1 << 16;
pub const REQUEST_BODY_LEN_MAX: u64 = 2_048;
pub const PIECE_LEN_MAX: u64 = 4_096;
pub const CHUNK_LEN_MAX: u64 = 8_192;
pub const INTERIMS_DRAWN_MAX: u64 = INTERIMS_MAX as u64 + 3;

const METHODS: [&str; 4] = ["GET", "POST", "HEAD", "PUT"];
const STATUSES: [u16; 6] = [200, 200, 404, 204, 304, 500];
const RESET_KIND: Kind = Kind::TorNetworkTimeout;
const DRAIN_ROUNDS_MAX: usize = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Framing {
    Length,
    Chunked,
    UntilClose,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ending {
    Clean,
    Truncate,
    Reset,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coding {
    Identity,
    Gzip(GzipShape),
    CallerGzip,
    CallerRange,
}

impl Coding {
    fn draw(drbg: &mut Drbg) -> Self {
        match drbg.draw(8) {
            0..=2 => Self::Identity,
            3..=5 => Self::Gzip(GzipShape::ALL[usize::try_from(drbg.draw(5)).unwrap_or(0)]),
            6 => Self::CallerGzip,
            _ => Self::CallerRange,
        }
    }

    fn encodes(self) -> bool {
        matches!(self, Self::Gzip(_) | Self::CallerGzip)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpPlan {
    pub method: &'static str,
    pub request_body_len: u64,
    pub status: u16,
    pub interims: u64,
    pub framing: Framing,
    pub body_len: u64,
    pub ending: Ending,
    pub piece_len_max: u64,
    pub coding: Coding,
    pub coding_seed: u64,
}

impl HttpPlan {
    pub fn draw(seed: u64) -> Self {
        let mut drbg = drbg(seed, b'h');
        let method = METHODS[usize::try_from(drbg.draw(4)).unwrap_or(0)];
        let request_body_len = match method {
            "POST" | "PUT" => drbg.draw(REQUEST_BODY_LEN_MAX),
            _ => 0,
        };
        let status = STATUSES[usize::try_from(drbg.draw(6)).unwrap_or(0)];
        let interims = if drbg.draw(4) == 0 {
            drbg.draw(INTERIMS_DRAWN_MAX)
        } else {
            0
        };
        let framing = [Framing::Length, Framing::Chunked, Framing::UntilClose]
            [usize::try_from(drbg.draw(3)).unwrap_or(0)];
        let body_len = drbg.draw(HTTP_BODY_LEN_MAX);
        let ending = [
            Ending::Clean,
            Ending::Clean,
            Ending::Truncate,
            Ending::Reset,
        ][usize::try_from(drbg.draw(4)).unwrap_or(0)];
        Self {
            method,
            request_body_len,
            status,
            interims,
            framing,
            body_len,
            ending,
            piece_len_max: 1 + drbg.draw(PIECE_LEN_MAX),
            coding: Coding::draw(&mut drbg),
            coding_seed: drbg.draw(u64::MAX),
        }
    }

    fn no_body(&self) -> bool {
        self.method == "HEAD" || self.status == 204 || self.status == 304
    }

    fn decodes(&self) -> bool {
        matches!(self.coding, Coding::Gzip(_)) && !self.no_body()
    }

    fn framing(&self) -> Framing {
        match (self.no_body(), self.coding.encodes(), self.framing) {
            (true, _, _) | (false, true, Framing::UntilClose) => Framing::Length,
            (false, _, framing) => framing,
        }
    }
}

struct Wire {
    bytes: Vec<u8>,
    payload: Vec<u8>,
    breaks: Vec<usize>,
    interim_ends: Vec<usize>,
    head_end: usize,
    framing: Framing,
}

fn fill(drbg: &mut Drbg, len: u64) -> Vec<u8> {
    (0..len)
        .map(|_| u8::try_from(drbg.draw(256)).unwrap_or(0))
        .collect()
}

fn body_source(plan: &HttpPlan, drbg: &mut Drbg) -> (Vec<u8>, Vec<u8>, Vec<usize>) {
    if plan.no_body() {
        return (Vec::new(), Vec::new(), Vec::new());
    }
    match plan.coding {
        Coding::Gzip(shape) => {
            let GzipPeer {
                payload,
                wire,
                cuts,
            } = gzip_peer(shape, plan.coding_seed);
            (wire, payload, cuts)
        }
        Coding::CallerGzip => {
            let peer = gzip_peer(GzipShape::Whole, plan.coding_seed);
            (peer.wire.clone(), peer.wire, peer.cuts)
        }
        Coding::Identity | Coding::CallerRange => {
            let payload = fill(drbg, plan.body_len);
            (payload.clone(), payload, Vec::new())
        }
    }
}

fn interims(plan: &HttpPlan, bytes: &mut Vec<u8>) -> Vec<usize> {
    let mut interim_ends = Vec::new();
    for index in 0..plan.interims {
        let interim: &[u8] = if index % 2 == 0 {
            b"HTTP/1.1 100 Continue\r\n\r\n"
        } else {
            b"HTTP/1.1 103 Early Hints\r\nlink: </a>; rel=preload\r\n\r\n"
        };
        bytes.extend_from_slice(interim);
        interim_ends.push(bytes.len());
    }
    interim_ends
}

fn response(plan: &HttpPlan, drbg: &mut Drbg) -> Wire {
    let mut bytes = Vec::new();
    let interim_ends = interims(plan, &mut bytes);
    let framing = plan.framing();
    let (body, payload, cuts) = body_source(plan, drbg);
    let mut head = format!(
        "HTTP/1.1 {} Sim\r\ncontent-type: application/octet-stream\r\n",
        plan.status
    );
    if plan.coding.encodes() {
        head.push_str("content-encoding: gzip\r\n");
    }
    let length = if plan.no_body() {
        plan.body_len
    } else {
        u64::try_from(body.len()).unwrap_or(0)
    };
    match framing {
        Framing::Length if plan.status != 204 && plan.status != 304 => {
            let _ = write!(head, "content-length: {length}\r\n");
        }
        Framing::Chunked => head.push_str("transfer-encoding: chunked\r\n"),
        Framing::Length | Framing::UntilClose => {}
    }
    head.push_str("\r\n");
    bytes.extend_from_slice(head.as_bytes());
    let head_end = bytes.len();
    let breaks = match framing {
        Framing::Chunked if !cuts.is_empty() => chunk_at(&body, &cuts, &mut bytes),
        Framing::Chunked => {
            chunk(&body, drbg, &mut bytes);
            Vec::new()
        }
        Framing::Length | Framing::UntilClose => {
            bytes.extend_from_slice(&body);
            cuts.iter().map(|cut| head_end + cut).collect()
        }
    };
    Wire {
        bytes,
        payload,
        breaks,
        interim_ends,
        head_end,
        framing,
    }
}

fn chunk_at(body: &[u8], cuts: &[usize], out: &mut Vec<u8>) -> Vec<usize> {
    let mut breaks = Vec::new();
    let mut from = 0;
    for &cut in cuts.iter().chain(core::iter::once(&body.len())) {
        let piece = body.get(from..cut).unwrap_or_default();
        from = cut;
        out.extend_from_slice(format!("{:x}\r\n", piece.len()).as_bytes());
        breaks.push(out.len());
        out.extend_from_slice(piece);
        out.extend_from_slice(b"\r\n");
    }
    out.extend_from_slice(b"0\r\n\r\n");
    breaks
}

fn chunk(payload: &[u8], drbg: &mut Drbg, out: &mut Vec<u8>) {
    let mut rest = payload;
    for _ in 0..payload.len() {
        if rest.is_empty() {
            break;
        }
        let len = usize::try_from(1 + drbg.draw(CHUNK_LEN_MAX))
            .unwrap_or(1)
            .min(rest.len());
        let (piece, tail) = rest.split_at(len);
        out.extend_from_slice(format!("{len:x}\r\n").as_bytes());
        out.extend_from_slice(piece);
        out.extend_from_slice(b"\r\n");
        rest = tail;
    }
    out.extend_from_slice(b"0\r\n\r\n");
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Done,
    TooManyInterims,
    ClosedEarly,
    Body,
    Lost,
    GzipTruncated,
    GzipCorrupt,
    GzipTooLarge,
}

struct Expected {
    status: Option<u16>,
    end: End,
    early: Option<End>,
    body_len: Option<usize>,
}

fn decoded(plan: &HttpPlan, expected: Expected) -> Expected {
    let Coding::Gzip(shape) = plan.coding else {
        return expected;
    };
    if !plan.decodes() || expected.status.is_none() {
        return expected;
    }
    let spoiled = match shape {
        GzipShape::Whole | GzipShape::Members => return expected,
        GzipShape::Truncated => End::GzipTruncated,
        GzipShape::Corrupt => End::GzipCorrupt,
        GzipShape::Bomb => End::GzipTooLarge,
    };
    if expected.end == End::Done {
        return Expected {
            end: spoiled,
            body_len: None,
            ..expected
        };
    }
    let early = (spoiled != End::GzipTruncated).then_some(spoiled);
    Expected { early, ..expected }
}

fn expected(plan: &HttpPlan, wire: &Wire, cut: usize) -> Expected {
    let early = match plan.ending {
        Ending::Reset => End::Lost,
        Ending::Clean | Ending::Truncate => End::ClosedEarly,
    };
    let limit = usize::from(INTERIMS_MAX);
    if let Some(&fail_at) = wire.interim_ends.get(limit)
        && cut >= fail_at
    {
        return Expected {
            status: None,
            end: End::TooManyInterims,
            early: None,
            body_len: None,
        };
    }
    if cut < wire.head_end {
        return Expected {
            status: None,
            end: early,
            early: None,
            body_len: None,
        };
    }
    let status = Some(plan.status);
    let whole = cut == wire.bytes.len();
    let end = match (plan.no_body(), wire.framing, plan.ending) {
        (true, _, _) | (false, Framing::UntilClose, Ending::Clean | Ending::Truncate) => End::Done,
        (false, Framing::Length | Framing::Chunked, _) if whole => End::Done,
        (false, _, Ending::Reset) => End::Lost,
        (false, _, Ending::Clean | Ending::Truncate) => End::Body,
    };
    let body_len = match (end, wire.framing) {
        (End::Done, Framing::UntilClose) => Some(cut - wire.head_end),
        (End::Done, Framing::Length | Framing::Chunked) => Some(wire.payload.len()),
        _ => None,
    };
    decoded(
        plan,
        Expected {
            status,
            end,
            early: None,
            body_len,
        },
    )
}

fn request(plan: &HttpPlan, drbg: &mut Drbg) -> Request {
    Request {
        method: plan.method.to_string(),
        scheme: Scheme::Http,
        host: "echo.test".to_string(),
        port: 8080,
        authority: "echo.test:8080".to_string(),
        target: "/echo?q=1".to_string(),
        headers: request_headers(plan),
        body: fill(drbg, plan.request_body_len),
    }
}

fn request_headers(plan: &HttpPlan) -> Vec<(String, Vec<u8>)> {
    let mut headers = std::vec![
        ("Content-Type".to_string(), b"application/json".to_vec()),
        ("Transfer-Encoding".to_string(), b"chunked".to_vec()),
        ("Connection".to_string(), b"keep-alive".to_vec()),
    ];
    match plan.coding {
        Coding::CallerGzip => headers.push(("accept-encoding".to_string(), b"gzip".to_vec())),
        Coding::CallerRange => headers.push(("Range".to_string(), b"bytes=0-".to_vec())),
        Coding::Identity | Coding::Gzip(_) => {}
    }
    headers
}

fn check_coding_asked(plan: &HttpPlan, text: &str) -> Result<(), String> {
    let asked = text
        .split("\r\n")
        .filter(|line| line.to_ascii_lowercase().starts_with("accept-encoding:"))
        .count();
    let expected = match plan.coding {
        Coding::Identity | Coding::Gzip(_) | Coding::CallerGzip => 1,
        Coding::CallerRange => 0,
    };
    if asked != expected
        || (expected == 1
            && !text
                .to_ascii_lowercase()
                .contains("accept-encoding: gzip\r\n"))
    {
        return Err(format!(
            "the request carries {asked} Accept-Encoding lines over the caller's {:?}: {text:?}",
            plan.coding
        ));
    }
    Ok(())
}

fn check_request(plan: &HttpPlan, sent: &Request, bytes: &[u8]) -> Result<(), String> {
    let text = String::from_utf8_lossy(bytes);
    let line = format!("{} /echo?q=1 HTTP/1.1\r\n", plan.method);
    let length = format!("Content-Length: {}\r\n", sent.body.len());
    let wants_length = !sent.body.is_empty() || plan.method == "POST" || plan.method == "PUT";
    let checks = [
        (text.starts_with(&line), "the request line"),
        (text.contains("Host: echo.test:8080\r\n"), "the Host line"),
        (
            !text.contains("Connection"),
            "the caller's Connection dropped, the connection kept open",
        ),
        (
            !text.contains("Transfer-Encoding"),
            "the caller's Transfer-Encoding dropped",
        ),
        (
            text.contains("Content-Type: application/json\r\n"),
            "the caller's header kept",
        ),
        (
            text.contains(&length) == wants_length,
            "Content-Length when a body is sent",
        ),
        (bytes.ends_with(&sent.body), "the body last"),
    ];
    match checks.iter().find(|(held, _)| !held) {
        Some((_, what)) => Err(format!("the request lacks {what}: {text:?}")),
        None => check_coding_asked(plan, &text),
    }
}

pub fn judge_http(seed: u64) -> Result<Verdict, String> {
    judge_http_plan(seed, &HttpPlan::draw(seed))
}

pub fn judge_http_plan(seed: u64, plan: &HttpPlan) -> Result<Verdict, String> {
    run(seed, plan).map_err(|why| format!("http seed {seed} {plan:?}: {why}"))
}

fn run(seed: u64, plan: &HttpPlan) -> Result<Verdict, String> {
    let mut drbg = drbg(seed, b'r');
    let sent = request(plan, &mut drbg);
    let wire = response(plan, &mut drbg);
    let cut = match plan.ending {
        Ending::Clean => wire.bytes.len(),
        Ending::Truncate | Ending::Reset => {
            let len = u64::try_from(wire.bytes.len()).unwrap_or(0);
            usize::try_from(drbg.draw(len.max(1))).unwrap_or(0)
        }
    };
    let mut exchange = Exchange::new(&sent, &provider::SIM, None, 0)
        .map_err(|error| format!("the exchange refused the request: {error:?}"))?;
    let mut steps = Vec::new();
    exchange.start(Offer::Http1, &mut steps);
    let mut sent_at = 0;
    for _ in 0..wire.bytes.len() {
        if sent_at >= cut {
            break;
        }
        let len = usize::try_from(1 + drbg.draw(plan.piece_len_max)).unwrap_or(1);
        let next_break = wire.breaks.iter().find(|at| **at > sent_at).copied();
        let end = (sent_at + len)
            .min(cut)
            .min(next_break.unwrap_or(usize::MAX));
        exchange.receive(&wire.bytes[sent_at..end], &mut steps);
        sent_at = end;
    }
    let kind = (plan.ending == Ending::Reset).then_some(RESET_KIND);
    exchange.closed(kind, &mut steps);
    let steps = read_all(steps);
    let mut digest = Digest(Digest::OFFSET);
    digest.add(format!("{plan:?} cut {cut}").as_bytes());
    for step in &steps {
        let line: String = format!("{step:?}").chars().take(160).collect();
        if std::env::var_os("SIM_TRACE").is_some() {
            std::eprintln!("{line}");
        }
        digest.add(line.as_bytes());
    }
    let first = expected(plan, &wire, cut);
    check(plan, &sent, &wire, &steps, &first)?;
    let framed = first.end == End::Done
        || (plan.decodes() && first.status.is_some() && cut == wire.bytes.len());
    let reusable = framed && wire.framing != Framing::UntilClose;
    let conn = match (exchange.into_idle(), reusable) {
        (Some(conn), true) => conn,
        (None, false) => return Ok(Verdict::Pass { digest: digest.0 }),
        (None, true) => return Err("a response ended by its framing closed the connection".into()),
        (Some(_), false) => return Err("a response not ended by its framing kept it open".into()),
    };
    let mut again = Exchange::resume(conn, &sent, &provider::SIM)
        .map_err(|error| format!("the open connection refused the request: {error:?}"))?;
    let mut steps = Vec::new();
    again.start(Offer::Http1, &mut steps);
    again.receive(&wire.bytes, &mut steps);
    let steps = read_all(steps);
    digest.add(format!("again {steps:?}").as_bytes());
    check(
        plan,
        &sent,
        &wire,
        &steps,
        &expected(plan, &wire, wire.bytes.len()),
    )?;
    Ok(Verdict::Pass { digest: digest.0 })
}

fn check(
    plan: &HttpPlan,
    sent: &Request,
    wire: &Wire,
    steps: &[Step],
    expected: &Expected,
) -> Result<(), String> {
    let Some((Step::Write(bytes), rest)) = steps.split_first() else {
        return Err(format!("the exchange began with {:?}", steps.first()));
    };
    check_request(plan, sent, bytes)?;
    let mut status = None;
    let mut body = Vec::new();
    let mut end = None;
    for step in rest {
        if end.is_some() {
            return Err(format!("{step:?} after the exchange ended"));
        }
        match step {
            Step::Head {
                status: got,
                headers,
                ..
            } if status.is_none() => {
                check_head_coding(plan, headers)?;
                status = Some(*got);
            }
            Step::Body(bytes) if status.is_some() => body.extend_from_slice(bytes),
            Step::Done => end = Some(End::Done),
            Step::Failed(FetchError::TooManyInterims) => end = Some(End::TooManyInterims),
            Step::Failed(FetchError::ClosedEarly) => end = Some(End::ClosedEarly),
            Step::Failed(FetchError::Body(_)) => end = Some(End::Body),
            Step::Failed(FetchError::Lost(kind)) if *kind == RESET_KIND => end = Some(End::Lost),
            Step::Failed(FetchError::Gunzip(CodingError::Truncated)) => {
                end = Some(End::GzipTruncated);
            }
            Step::Failed(FetchError::Gunzip(CodingError::Corrupt(_))) => {
                end = Some(End::GzipCorrupt);
            }
            Step::Failed(FetchError::Gunzip(CodingError::TooLarge)) => {
                end = Some(End::GzipTooLarge);
            }
            other => return Err(format!("an unexpected {other:?}")),
        }
    }
    let ended = end == Some(expected.end) || (end.is_some() && end == expected.early);
    if status != expected.status || !ended {
        return Err(format!(
            "status {status:?} and end {end:?}, expected {:?} and {:?}",
            expected.status, expected.end
        ));
    }
    let exact = expected.body_len.is_none_or(|len| body.len() == len);
    if !exact || !wire.payload.starts_with(&body) {
        return Err(format!(
            "a body of {} bytes, expected {:?} bytes of the payload's {}",
            body.len(),
            expected.body_len,
            wire.payload.len()
        ));
    }
    Ok(())
}

fn read_all(steps: Vec<Step>) -> Vec<Step> {
    let mut decoder: Option<Decoder> = None;
    let mut out = Vec::new();
    for step in steps {
        match step {
            Step::Head { coded: true, .. } => {
                decoder = Some(Decoder::new());
                out.push(step);
            }
            Step::Body(bytes) => match decoder.as_mut() {
                Some(decoder) => {
                    if let Err(error) = drain(decoder, &bytes, &mut out) {
                        out.push(Step::Failed(error));
                        return out;
                    }
                }
                None => out.push(Step::Body(bytes)),
            },
            Step::Done => match decoder.as_ref().map(Decoder::finish) {
                Some(Err(error)) => out.push(Step::Failed(error)),
                Some(Ok(())) | None => out.push(Step::Done),
            },
            step => out.push(step),
        }
    }
    out
}

fn drain(decoder: &mut Decoder, encoded: &[u8], out: &mut Vec<Step>) -> Result<(), FetchError> {
    decoder.push(encoded)?;
    // Bound: each round decodes the reader's whole room or drains the decoder; a body here decodes to at most 2 MiB.
    for _ in 0..DRAIN_ROUNDS_MAX {
        let mut pieces = Vec::new();
        let _ = decoder.decode(0, &mut pieces)?;
        out.extend(pieces.into_iter().map(Step::Body));
        if decoder.is_drained() {
            return Ok(());
        }
    }
    Err(FetchError::ResponseTooLarge)
}

fn check_head_coding(plan: &HttpPlan, headers: &[(String, Vec<u8>)]) -> Result<(), String> {
    let has = |wanted: &str| headers.iter().any(|(name, _)| name == wanted);
    let (coded, sized) = (has("content-encoding"), has("content-length"));
    if plan.decodes() && (coded || sized) {
        return Err(format!(
            "a decoded gzip response kept its length or coding: {headers:?}"
        ));
    }
    if plan.coding.encodes() && !plan.decodes() && !coded {
        return Err(format!(
            "a response the worker did not decode lost its coding: {headers:?}"
        ));
    }
    Ok(())
}

const LOSS_REPLY_HEAD: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Le";
const LOSS_REPLY_BODY: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n01234";
const LOSS_REPLY_WHOLE: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok";

#[derive(Clone, Copy, Debug)]
pub struct Loss {
    pub name: &'static str,
    pub scheme: Scheme,
    pub connected: bool,
    pub reply: &'static [u8],
    pub reused: bool,
    pub kind: Kind,
    pub exit_failure: bool,
}

const fn loss(name: &'static str, scheme: Scheme, connected: bool, kind: Kind) -> Loss {
    Loss {
        name,
        scheme,
        connected,
        reply: b"",
        reused: false,
        kind,
        exit_failure: false,
    }
}

pub const LOSSES: &[Loss] = &[
    Loss {
        exit_failure: true,
        ..loss(
            "tls refused before CONNECTED",
            Scheme::Https,
            false,
            Kind::ExitPolicyRejected,
        )
    },
    loss(
        "plain refused with the request queued",
        Scheme::Http,
        false,
        Kind::ExitPolicyRejected,
    ),
    loss(
        "tls lost in the handshake",
        Scheme::Https,
        true,
        Kind::CircuitCollapse,
    ),
    loss(
        "plain lost after the request",
        Scheme::Http,
        true,
        Kind::RemoteStreamReset,
    ),
    loss(
        "circuit collapse after the request",
        Scheme::Http,
        true,
        Kind::CircuitCollapse,
    ),
    Loss {
        reply: LOSS_REPLY_HEAD,
        ..loss(
            "lost in the response head",
            Scheme::Http,
            true,
            Kind::CircuitCollapse,
        )
    },
    Loss {
        reply: LOSS_REPLY_BODY,
        ..loss(
            "lost in the response body",
            Scheme::Http,
            true,
            Kind::RemoteStreamReset,
        )
    },
    Loss {
        reused: true,
        ..loss(
            "lost on a reused connection",
            Scheme::Http,
            true,
            Kind::CircuitCollapse,
        )
    },
];

pub fn judge_losses() -> Result<(), String> {
    let roots = crate::roots::mozilla();
    let mut wrong = Vec::new();
    for case in LOSSES {
        let got = lose(case, &roots).map_err(|why| format!("{}: {why}", case.name))?;
        let wanted = if case.exit_failure {
            FetchError::Tor(case.kind)
        } else {
            FetchError::Lost(case.kind)
        };
        if got != wanted || got.tor_kind().is_some() != case.exit_failure {
            wrong.push(format!(
                "{}: ended with {got:?}, expected {wanted:?}",
                case.name
            ));
        }
    }
    if wrong.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{} of {} rows:\n{}",
        wrong.len(),
        LOSSES.len(),
        wrong.join("\n")
    ))
}

fn lose(
    case: &Loss,
    roots: &alloc::sync::Arc<tls_client::roots::Roots>,
) -> Result<FetchError, String> {
    let sent = Request {
        method: "POST".to_string(),
        scheme: case.scheme,
        host: "echo.test".to_string(),
        port: 443,
        authority: "echo.test".to_string(),
        target: "/".to_string(),
        headers: Vec::new(),
        body: b"{}".to_vec(),
    };
    let mut steps = Vec::new();
    let mut exchange = Exchange::new(
        &sent,
        &provider::SIM,
        Some((
            roots,
            crate::known::KnownChains::unshared(0, "echo.test", 443),
        )),
        0,
    )
    .map_err(|error| format!("the exchange refused the request: {error:?}"))?;
    if case.reused {
        exchange.connected(0);
        exchange.start(Offer::Http1, &mut steps);
        exchange.receive(LOSS_REPLY_WHOLE, &mut steps);
        let wire = exchange
            .into_idle()
            .ok_or("a whole response closed the connection")?;
        exchange = Exchange::resume(wire, &sent, &provider::SIM)
            .map_err(|error| format!("the open connection refused the request: {error:?}"))?;
    } else if case.connected {
        exchange.connected(0);
    }
    exchange.start(Offer::Http1, &mut steps);
    exchange.receive(case.reply, &mut steps);
    exchange.closed(Some(case.kind), &mut steps);
    match steps.last() {
        Some(Step::Failed(error)) => Ok(*error),
        other => Err(format!("the exchange ended with {other:?}")),
    }
}
