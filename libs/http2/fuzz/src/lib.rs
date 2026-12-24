use std::io;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};

use bytes::{BufMut as _, BytesMut};
use futures_core::Stream;
use h2::frame::Frame;
use http2::hpack::{Decoder, Encoder, HpackError, Indexing, copied_bytes_max};
use http2::{Connection, Event, Fields, Opened, Request, Violation};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};

pub const CLASSES: &[&str] = &[
    "hpack: both decode, same fields",
    "hpack: both refuse",
    "hpack: h2 resets, ours decodes",
    "hpack: h2 refuses a field ours reads",
    "hpack: round trip",
    "frames: ours fails",
    "frames: h2 refuses first",
    "frames: splits agree",
    "frames: output reads in h2",
    "frames: head",
    "frames: data",
    "frames: reset",
];

#[derive(Default, Debug, Clone)]
pub struct Counts {
    pub inputs: u64,
    pub reached: [u64; 12],
    pub digest: u64,
}

impl Counts {
    fn reach(&mut self, class: usize, detail: u64) {
        self.reached[class] += 1;
        self.digest = (self.digest ^ (class as u64 + 1))
            .wrapping_mul(0x100_0000_01b3)
            .rotate_left(5)
            ^ detail;
    }
}

const FRAME_BYTES: usize = 16_384;
const LIST_BYTES: usize = 1 << 24;
const POLLS_MAX: usize = 1 << 16;

struct Wire {
    input: Vec<u8>,
    at: usize,
}

impl AsyncRead for Wire {
    fn poll_read(
        mut self: Pin<&mut Self>,
        _cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let rest = &self.input[self.at..];
        let count = rest.len().min(buf.remaining());
        buf.put_slice(&rest[..count]);
        self.at += count;
        Poll::Ready(Ok(()))
    }
}

impl AsyncWrite for Wire {
    fn poll_write(
        self: Pin<&mut Self>,
        _cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        Poll::Ready(Ok(buf.len()))
    }

    fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

#[derive(Debug)]
pub enum Item {
    Frame(Box<Frame>),
    Reset,
    GoAway(u32),
}

pub fn h2_items(input: &[u8]) -> Vec<Item> {
    let wire = Wire {
        input: input.to_vec(),
        at: 0,
    };
    let mut codec: h2::Codec<Wire, bytes::Bytes> = h2::Codec::new(wire);
    codec.set_max_recv_header_list_size(LIST_BYTES);
    let mut cx = Context::from_waker(Waker::noop());
    let mut items = Vec::new();
    for _ in 0..POLLS_MAX {
        match Pin::new(&mut codec).poll_next(&mut cx) {
            Poll::Ready(Some(Ok(frame))) => items.push(Item::Frame(Box::new(frame))),
            Poll::Ready(Some(Err(h2::proto::Error::Reset(..)))) => items.push(Item::Reset),
            Poll::Ready(Some(Err(h2::proto::Error::GoAway(_, reason, _)))) => {
                items.push(Item::GoAway(reason.into()));
                break;
            }
            Poll::Ready(Some(Err(h2::proto::Error::Io(..))) | None) | Poll::Pending => break,
        }
    }
    items
}

fn frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let length = u32::try_from(payload.len())
        .expect("a small frame")
        .to_be_bytes();
    let mut out = vec![length[1], length[2], length[3], kind, flags];
    out.extend_from_slice(&stream.to_be_bytes());
    out.extend_from_slice(payload);
    out
}

type Lines = Vec<(Vec<u8>, Vec<u8>)>;

fn lines(fields: &Fields) -> Lines {
    fields
        .iter()
        .map(|(name, value)| (name.to_vec(), value.to_vec()))
        .collect()
}

fn h2_lines(frame: Frame) -> Option<Lines> {
    let Frame::Headers(headers) = frame else {
        return None;
    };
    let (pseudo, fields) = headers.into_parts();
    let mut out: Lines = Vec::new();
    let mut put = |name: &str, value: Option<&str>| {
        if let Some(value) = value {
            out.push((name.as_bytes().to_vec(), value.as_bytes().to_vec()));
        }
    };
    put(":method", pseudo.method.as_ref().map(http::Method::as_str));
    put(":scheme", pseudo.scheme.as_deref());
    put(":authority", pseudo.authority.as_deref());
    put(":path", pseudo.path.as_deref());
    put(
        ":protocol",
        pseudo.protocol.as_ref().map(h2::ext::Protocol::as_str),
    );
    put(
        ":status",
        pseudo.status.as_ref().map(http::StatusCode::as_str),
    );
    for (name, value) in &fields {
        out.push((name.as_str().as_bytes().to_vec(), value.as_bytes().to_vec()));
    }
    Some(out)
}

fn sorted(mut lines: Lines) -> Lines {
    lines.sort();
    lines
}

fn is_lower_token(byte: u8) -> bool {
    matches!(byte, b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' | b'-' | b'.' | b'^'
        | b'_' | b'`' | b'|' | b'~' | b'0'..=b'9' | b'a'..=b'z')
}

fn is_h2_value(value: &[u8]) -> bool {
    value
        .iter()
        .all(|byte| *byte == b'\t' || (*byte >= b' ' && *byte != 0x7f))
}

fn is_method(value: &[u8]) -> bool {
    !value.is_empty()
        && value
            .iter()
            .all(|byte| is_lower_token(*byte) || byte.is_ascii_uppercase())
}

fn h2_refuses_line(name: &[u8], value: &[u8]) -> bool {
    match name {
        b":authority" | b":scheme" | b":path" | b":protocol" => std::str::from_utf8(value).is_err(),
        b":method" => !is_method(value),
        b":status" => http::StatusCode::from_bytes(value).is_err(),
        [b':', ..] => true,
        _ => name.is_empty() || !name.iter().copied().all(is_lower_token) || !is_h2_value(value),
    }
}

pub fn h2_refuses(lines: &Lines) -> bool {
    lines
        .iter()
        .any(|(name, value)| h2_refuses_line(name, value))
}

fn split_blocks(data: &[u8]) -> (&[u8], &[u8]) {
    let Some((first, rest)) = data.split_first() else {
        return (&[], &[]);
    };
    let at = usize::from(*first).min(rest.len());
    let (one, two) = rest.split_at(at);
    (
        &one[..one.len().min(FRAME_BYTES)],
        &two[..two.len().min(FRAME_BYTES)],
    )
}

pub fn check_hpack(data: &[u8], counts: &mut Counts) {
    counts.inputs += 1;
    let (one, two) = split_blocks(data);
    let mut input = frame(0x1, 0x4, 1, one);
    input.extend(frame(0x1, 0x4, 3, two));
    let mut items = h2_items(&input).into_iter();
    let mut decoder = Decoder::new();
    for (at, block) in [one, two].into_iter().enumerate() {
        let mut fields = Fields::new();
        let ours = decoder.decode(block, &mut fields, LIST_BYTES).map(|decoded| {
            assert!(
                decoded.copied_bytes <= copied_bytes_max(block.len(), LIST_BYTES),
                "a block copies more than its bound: {block:02x?}"
            );
            lines(&fields)
        });
        if ours == Err(HpackError::Expansion) {
            return counts.reach(1, at as u64);
        }
        match (items.next(), ours) {
            (Some(Item::GoAway(_)), Err(_)) => return counts.reach(1, at as u64),
            (Some(Item::GoAway(_)), Ok(ours)) => {
                assert!(
                    h2_refuses(&ours),
                    "h2 refused a block ours decodes cleanly: {block:02x?} -> {ours:?}"
                );
                return counts.reach(3, ours.len() as u64);
            }
            (item, Err(error)) => {
                panic!("ours refused {block:02x?} ({error:?}) and h2 did not: {item:?}")
            }
            (Some(Item::Reset), Ok(ours)) => counts.reach(2, ours.len() as u64),
            (Some(Item::Frame(theirs)), Ok(ours)) => {
                let theirs = h2_lines(*theirs).expect("a HEADERS frame");
                assert_eq!(
                    sorted(ours.clone()),
                    sorted(theirs),
                    "fields of {block:02x?}"
                );
                counts.reach(0, ours.len() as u64);
            }
            (None, Ok(_)) => panic!("h2 stopped early on {input:02x?}"),
        }
    }
    round_trip(data, counts);
}

fn round_trip(data: &[u8], counts: &mut Counts) {
    let mut wanted: Lines = Vec::new();
    for chunk in data.chunks(7) {
        let name: Vec<u8> = b"x-"
            .iter()
            .copied()
            .chain(chunk.iter().take(3).map(|byte| b'a' + byte % 26))
            .collect();
        let value: Vec<u8> = chunk.iter().skip(3).map(|byte| b' ' + byte % 95).collect();
        let value = value.trim_ascii().to_vec();
        wanted.push((name, value));
    }
    let mut encoder = Encoder::new();
    let mut block = BytesMut::new();
    let mut ours = Decoder::new();
    for (round, lines) in wanted.chunks(5).enumerate() {
        let mut out = Vec::new();
        encoder.begin(&mut out);
        for (index, (name, value)) in lines.iter().enumerate() {
            let indexing = match (round + index) % 3 {
                0 => Indexing::Incremental,
                1 => Indexing::Without,
                _ => Indexing::Never,
            };
            encoder.field(name, value, indexing, &mut out);
        }
        let mut fields = Fields::new();
        ours.decode(&out, &mut fields, LIST_BYTES)
            .expect("ours reads its own block");
        assert_eq!(crate::lines(&fields), lines.to_vec(), "ours round trips");
        block.put_slice(&frame(
            0x1,
            0x4,
            1 + 2 * u32::try_from(round).expect("few rounds"),
            &out,
        ));
    }
    let items = h2_items(&block);
    for (item, lines) in items.into_iter().zip(wanted.chunks(5)) {
        let Item::Frame(frame) = item else {
            panic!("h2 refused a block ours wrote: {item:?}");
        };
        assert_eq!(
            sorted(h2_lines(*frame).expect("headers")),
            sorted(lines.to_vec())
        );
    }
    counts.reach(4, wanted.len() as u64);
}

const SERVER_SETTINGS: [u8; 9] = [0, 0, 0, 4, 0, 0, 0, 0, 0];
const GET: Request<'_> = Request {
    method: "GET",
    scheme: "https",
    authority: "a.example",
    path: "/",
    fields: &[],
};

struct Run {
    events: Vec<String>,
    out: Vec<u8>,
    failed: Option<(usize, Violation)>,
}

fn opened() -> (Connection, Vec<u8>) {
    let mut out = Vec::new();
    let mut connection = Connection::start(&mut out);
    for method in ["GET", "GET", "HEAD", "POST"] {
        let request = Request { method, ..GET };
        let opened = connection
            .open(&request, method == "POST", &mut out)
            .expect("opens");
        if let Opened::Sending(body) = opened {
            let _ = connection.send_body(body, b"x", false, &mut out);
        }
    }
    (connection, out)
}

const UNFINISHED: u8 = 0xff;

fn units(input: &[u8]) -> Vec<(usize, usize, u8)> {
    let mut units = Vec::new();
    let mut at = 0;
    let mut open: Option<usize> = None;
    while input.len() >= at + 9 {
        let length = usize::from(input[at]) << 16
            | usize::from(input[at + 1]) << 8
            | usize::from(input[at + 2]);
        let (kind, flags) = (input[at + 3], input[at + 4]);
        let end = at + 9 + length;
        if end > input.len() || length > FRAME_BYTES {
            break;
        }
        let starts_block = matches!(kind, 0x1 | 0x5) && flags & 0x4 == 0;
        match open {
            Some(start) if kind == 0x9 && flags & 0x4 != 0 => {
                units.push((start, end, 0x1));
                open = None;
            }
            Some(_) if kind == 0x9 => {}
            Some(start) => {
                units.push((start, at, 0x1));
                open = None;
                units.push((at, end, kind));
            }
            None if starts_block => open = Some(at),
            None => units.push((at, end, kind)),
        }
        at = end;
    }
    if let Some(start) = open {
        units.push((start, at, UNFINISHED));
    }
    units
}

fn run(input: &[u8], cuts: &[usize], counts: &mut Counts) -> Run {
    let (mut connection, _) = opened();
    let mut run = Run {
        events: Vec::new(),
        out: Vec::new(),
        failed: None,
    };
    let mut held = Vec::new();
    let mut fed = 0;
    for &cut in cuts.iter().chain(std::iter::once(&input.len())) {
        let cut = cut.clamp(fed, input.len());
        held.extend_from_slice(&input[fed..cut]);
        fed = cut;
        let read = connection.read(&held, &mut run.out, &mut |event| {
            run.events.push(describe(&event, counts));
        });
        match read {
            Ok((next, used)) => {
                connection = next;
                held.drain(..used);
                connection.flushed();
            }
            Err(failed) => {
                run.failed = Some((fed - held.len(), failed.violation));
                return run;
            }
        }
    }
    run
}

fn describe(event: &Event<'_>, counts: &mut Counts) -> String {
    match event {
        Event::Head {
            stream,
            status,
            fields,
            end,
        } => {
            counts.reach(9, u64::from(*status));
            format!("head {} {status} {} {end}", stream.get(), fields.len())
        }
        Event::Data { stream, data, end } => {
            counts.reach(10, data.len() as u64);
            format!("data {} {} {end}", stream.get(), data.len())
        }
        Event::Reset {
            stream,
            code,
            unprocessed,
        } => {
            counts.reach(11, u64::from(code.0));
            format!("reset {} {} {unprocessed}", stream.get(), code.0)
        }
        other => format!("{other:?}"),
    }
}

pub fn check_frames(data: &[u8], counts: &mut Counts) {
    counts.inputs += 1;
    let Some((&shape, rest)) = data.split_first() else {
        return;
    };
    let mut input = if shape & 7 == 7 {
        Vec::new()
    } else {
        SERVER_SETTINGS.to_vec()
    };
    input.extend_from_slice(rest);
    let whole = run(&input, &[], counts);
    let cuts: Vec<usize> = rest
        .iter()
        .step_by(13)
        .scan(0, |at, byte| {
            *at += usize::from(*byte) + 1;
            Some(*at)
        })
        .collect();
    let split = run(&input, &cuts, counts);
    assert_eq!(whole.events, split.events, "events agree across splits");
    assert_eq!(
        whole.failed.map(|(_, violation)| violation),
        split.failed.map(|(_, violation)| violation)
    );
    assert_eq!(whole.out, split.out, "output agrees across splits");
    counts.reach(7, whole.events.len() as u64);
    check_output(&whole.out, counts);
    compare_with_h2(&input, &whole, counts);
}

fn check_output(out: &[u8], counts: &mut Counts) {
    let (_, mut written) = opened();
    written.extend_from_slice(out);
    let items = h2_items(&written[http2::PREFACE.len()..]);
    for item in &items {
        assert!(
            !matches!(item, Item::GoAway(_)),
            "h2 refused our output: {item:?}"
        );
    }
    counts.reach(8, items.len() as u64);
}

fn frame_level(violation: Violation) -> bool {
    match violation {
        Violation::Compression(HpackError::SizeUpdateAfterField) => false,
        Violation::FrameSize
        | Violation::Padding
        | Violation::Continuation
        | Violation::Compression(_) => true,
        _ => false,
    }
}

/// The header block of a unit: its fragments, without padding or priority.
fn block_of(unit: &[u8]) -> Option<Vec<u8>> {
    let mut block = Vec::new();
    let mut at = 0;
    while at < unit.len() {
        let length = usize::from(unit[at]) << 16
            | usize::from(unit[at + 1]) << 8
            | usize::from(unit[at + 2]);
        let (kind, flags) = (unit[at + 3], unit[at + 4]);
        let mut fragment = &unit[at + 9..at + 9 + length];
        if kind == 0x1 {
            if flags & 0x8 != 0 {
                let (&padding, rest) = fragment.split_first()?;
                fragment = rest.get(..rest.len().checked_sub(usize::from(padding))?)?;
            }
            if flags & 0x20 != 0 {
                fragment = fragment.get(5..)?;
            }
        }
        block.extend_from_slice(fragment);
        at += 9 + length;
    }
    Some(block)
}

/// Whether the first field h2's HPACK decoder refuses is on a stream the server had closed. h2
/// ends the connection for it. To http2 it is a malformed response, and a closed stream has none.
fn refuses_field_after_close(input: &[u8], units: &[(usize, usize, u8)]) -> bool {
    let mut decoder = Decoder::new();
    let mut closed = Vec::new();
    for &(start, end, kind) in units {
        let stream = &input[start + 5..start + 9];
        if kind == 0x1 {
            let mut fields = Fields::new();
            let Some(block) = block_of(&input[start..end]) else {
                return false;
            };
            if decoder.decode(&block, &mut fields, LIST_BYTES).is_err() {
                return false;
            }
            if h2_refuses(&lines(&fields)) {
                return closed.contains(&stream);
            }
        }
        if kind == 0x3 || (matches!(kind, 0x0 | 0x1) && input[start + 4] & 0x1 != 0) {
            closed.push(stream);
        }
    }
    false
}

fn compare_with_h2(input: &[u8], ours: &Run, counts: &mut Counts) {
    let units = units(input);
    let unfinished = units.last().is_some_and(|unit| unit.2 == UNFINISHED);
    let zero_stream_increment = units.iter().any(|&(start, end, kind)| {
        kind == 0x8
            && end == start + 13
            && input[start + 5..start + 9] != [0; 4]
            && input[start + 9..end] == [0; 4]
    });
    let items = h2_items(input);
    let h2_away = items.iter().any(|item| matches!(item, Item::GoAway(_)));
    let h2_objects = h2_away || items.iter().any(|item| matches!(item, Item::Reset));
    let ours_objects =
        ours.failed.is_some() || ours.events.iter().any(|event| event.starts_with("Failed"));
    if let Some((at, violation)) = ours.failed {
        assert!(
            !frame_level(violation) || h2_objects || unfinished,
            "ours refused at {at} ({violation:?}) frames h2 reads: {input:02x?}"
        );
        counts.reach(5, at as u64);
    }
    if h2_away && (zero_stream_increment || refuses_field_after_close(input, &units)) {
        counts.reach(6, 0);
    } else if h2_away && !unfinished {
        assert!(
            ours_objects,
            "h2 refused frames ours read: {:?} {input:02x?}",
            ours.events
        );
        counts.reach(6, items.len() as u64);
    }
}
