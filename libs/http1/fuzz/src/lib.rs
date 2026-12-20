//! The fuzz checks. `check_head` compares `parse_head` with httparse 1.10.1 under hyper's
//! parser configuration, and `check_chunked` compares `ChunkedDecoder`, fed in pieces, with
//! `model`, the chunked grammar of the Lean development written as a plain byte automaton.

mod model;

use http1::{
    AwaitingHead, Body, BodyEnd, BodyError, BodyFraming, ChunkedDecoder, ChunkedError,
    HEAD_BYTES_MAX, HEADERS_MAX, HeadError, HeadRead, ResponseHead, framing, parse_head,
    write_chunk, write_last_chunk,
};

/// The outcomes each check counts, so a run shows which ones it reached.
pub const CLASSES: [&str; 15] = [
    "head complete",
    "head partial",
    "head refused",
    "head status below 100",
    "head with a header",
    "head too many headers",
    "framing chunked",
    "framing length",
    "chunked done",
    "chunked partial",
    "chunked refused",
    "chunked in several pieces",
    "reader interim",
    "reader body done",
    "reader body closed",
];

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub inputs: u64,
    pub reached: [u64; CLASSES.len()],
}

impl Counts {
    fn hit(&mut self, class: &str) {
        let index = CLASSES
            .iter()
            .position(|name| *name == class)
            .expect("a class");
        self.reached[index] += 1;
    }
}

const HEAD_PREFIXES: [&[u8]; 4] = [
    b"",
    b"HTTP/1.1 ",
    b"HTTP/1.1 200 OK\r\n",
    b"HTTP/1.0 200 OK\r\n",
];

/// The first byte picks a prefix for the rest and a point to cut the input at; the parser must
/// agree with httparse on the whole input and on the bytes before the cut.
pub fn check_head(data: &[u8], counts: &mut Counts) {
    let Some((&choice, rest)) = data.split_first() else {
        return;
    };
    let mut input = HEAD_PREFIXES[usize::from(choice & 3)].to_vec();
    input.extend_from_slice(rest);
    let cut = usize::from(choice >> 2) * input.len() / 63;
    compare_head(&input[..cut.min(input.len())], &mut Counts::default());
    compare_head(&input, counts);
    counts.inputs += 1;
}

fn oracle_error(error: httparse::Error) -> HeadError {
    match error {
        httparse::Error::Version => HeadError::Version,
        httparse::Error::Status => HeadError::Status,
        httparse::Error::TooManyHeaders => HeadError::TooLarge,
        httparse::Error::HeaderName
        | httparse::Error::HeaderValue
        | httparse::Error::NewLine
        | httparse::Error::Token => HeadError::Header,
    }
}

fn compare_head(input: &[u8], counts: &mut Counts) {
    let mut headers = [httparse::EMPTY_HEADER; HEADERS_MAX];
    let mut theirs = httparse::Response::new(&mut headers);
    let parsed = theirs.parse(input);
    let ours = parse_head(input);
    let shown = String::from_utf8_lossy(input);
    match parsed {
        Ok(httparse::Status::Complete(used)) if used > HEAD_BYTES_MAX => {
            assert_eq!(ours, Err(HeadError::TooLarge), "{shown:?}");
        }
        Ok(httparse::Status::Complete(used)) => {
            let status = theirs.code.expect("a status");
            if status < 100 {
                counts.hit("head status below 100");
                assert_eq!(
                    ours,
                    Err(HeadError::Status),
                    "{shown:?}: hyper refuses {status}"
                );
                return;
            }
            let expected: Vec<(String, &[u8])> = theirs
                .headers
                .iter()
                .map(|header| (header.name.to_ascii_lowercase(), header.value))
                .collect();
            let Ok(Some((head, taken))) = ours else {
                panic!("{shown:?}: httparse reads a head, http1 {ours:?}");
            };
            assert_eq!(taken, used, "{shown:?}");
            let read: Vec<(String, &[u8])> = head
                .headers()
                .map(|(name, value)| (name.to_owned(), value))
                .collect();
            assert_eq!(
                (head.minor_version, head.status, read),
                (theirs.version.expect("a version"), status, expected),
                "{shown:?}"
            );
            counts.hit("head complete");
            if head.headers().len() > 0 {
                counts.hit("head with a header");
            }
            check_framing(&head, &input[taken..], counts);
            check_reader(input, &head, taken, counts);
        }
        Ok(httparse::Status::Partial) if input.len() >= HEAD_BYTES_MAX => {
            assert_eq!(ours, Err(HeadError::TooLarge), "{shown:?}");
        }
        Ok(httparse::Status::Partial) => {
            counts.hit("head partial");
            assert_eq!(ours, Ok(None), "{shown:?}");
        }
        Err(error) => {
            counts.hit("head refused");
            if error == httparse::Error::TooManyHeaders {
                counts.hit("head too many headers");
            }
            assert_eq!(ours, Err(oracle_error(error)), "{shown:?}");
        }
    }
}

fn check_framing(head: &ResponseHead, body: &[u8], counts: &mut Counts) {
    for request_is_head in [false, true] {
        let Ok((framing, keep_alive)) = framing(head, request_is_head) else {
            continue;
        };
        assert!(
            !(keep_alive && framing == BodyFraming::UntilClose),
            "a body that ends at the close ends the connection"
        );
        if request_is_head || head.is_interim() || matches!(head.status, 204 | 304) {
            assert_eq!(framing, BodyFraming::Empty);
        }
        match framing {
            BodyFraming::Chunked => {
                counts.hit("framing chunked");
                assert_eq!(decode_in_pieces(body, 0).0, model::decode(body));
            }
            BodyFraming::Length(_) => counts.hit("framing length"),
            BodyFraming::Empty | BodyFraming::UntilClose => {}
        }
    }
}

/// Drives the typestate reader over `input` and checks it against `parse_head`, `framing` and
/// the body each framing gives.
fn check_reader(input: &[u8], head: &ResponseHead, taken: usize, counts: &mut Counts) {
    for method in ["GET", "HEAD"] {
        let framed = framing(head, method == "HEAD");
        let read = AwaitingHead::for_method(method).read(input);
        let read = match (read, head.is_interim()) {
            (Err(error), false) => {
                assert_eq!(framed, Err(error), "a reader error comes from the framing");
                continue;
            }
            (Ok(HeadRead::Interim { used_bytes, .. }), true) => {
                counts.hit("reader interim");
                assert_eq!(used_bytes, taken);
                continue;
            }
            (Ok(read), false) => read,
            (read, _) => panic!("interim {} read as {read:?}", head.is_interim()),
        };
        let HeadRead::Final {
            head: final_head,
            body,
            used_bytes,
        } = read
        else {
            panic!("a complete final head reads as {read:?}");
        };
        assert_eq!(&final_head, head);
        assert_eq!(used_bytes, taken);
        let (framing, keep_alive) = framed.expect("the framing the reader used");
        let bytes = &input[taken..];
        let got = read_body(body, bytes);
        assert_eq!(
            got,
            expected_body(bytes, framing, keep_alive),
            "{framing:?}"
        );
        let closed = framing == BodyFraming::UntilClose || got.0.is_err();
        counts.hit(if closed {
            "reader body closed"
        } else {
            "reader body done"
        });
    }
}

type BodyOutcome = (Result<BodyEnd, BodyError>, Vec<u8>, usize);

/// Reads `bytes` in pieces of 7, and closes the connection after the last piece.
fn read_body(mut body: Body, bytes: &[u8]) -> BodyOutcome {
    let mut out = Vec::new();
    let mut taken = 0;
    // Bound: each turn takes a piece's bytes or returns, and `bytes` ends.
    loop {
        let reader = match body {
            Body::Done(end) => return (Ok(end), out, taken),
            Body::More(reader) => reader,
        };
        if taken == bytes.len() {
            return (reader.close(), out, taken);
        }
        let piece = &bytes[taken..bytes.len().min(taken + 7)];
        match reader.read(piece, &mut out) {
            Ok((next, used)) => {
                taken += used;
                body = next;
            }
            Err(error) => return (Err(error), out, taken),
        }
    }
}

fn expected_body(bytes: &[u8], framing: BodyFraming, keep_alive: bool) -> BodyOutcome {
    let end = Ok(BodyEnd { keep_alive });
    match framing {
        BodyFraming::Empty => (end, Vec::new(), 0),
        BodyFraming::Length(length) => match usize::try_from(length) {
            Ok(length) if length <= bytes.len() => (end, bytes[..length].to_vec(), length),
            _ => (Err(BodyError::Truncated), bytes.to_vec(), bytes.len()),
        },
        BodyFraming::Chunked => match decode_in_pieces(bytes, 0).0 {
            Ok((data, used, true)) => (end, data, used),
            Ok((data, used, false)) => (Err(BodyError::Truncated), data, used),
            Err(error) => {
                let (out, taken) = decoded_before_error(bytes);
                (Err(BodyError::Chunked(error)), out, taken)
            }
        },
        BodyFraming::UntilClose => (
            Ok(BodyEnd { keep_alive: false }),
            bytes.to_vec(),
            bytes.len(),
        ),
    }
}

/// The data a decoder fed `bytes` in pieces of 7 appends before its error, and the bytes of the
/// pieces it took whole.
fn decoded_before_error(bytes: &[u8]) -> (Vec<u8>, usize) {
    let mut decoder = ChunkedDecoder::new();
    let mut out = Vec::new();
    let mut taken = 0;
    for piece in bytes.chunks(7) {
        if decoder.decode(piece, &mut out).is_err() {
            break;
        }
        taken += piece.len();
    }
    (out, taken)
}

type Decoded = Result<(Vec<u8>, usize, bool), ChunkedError>;

/// Decodes `body` in pieces whose sizes come from `seed`: 0 gives one piece, and others pieces
/// of 1 to 64 bytes.
fn decode_in_pieces(body: &[u8], seed: u8) -> (Decoded, usize) {
    let mut decoder = ChunkedDecoder::new();
    let mut out = Vec::new();
    let mut taken = 0;
    let mut state = u32::from(seed) | 0x100;
    let mut pieces = 0;
    // Bound: each turn takes bytes of `body` or returns, as the decoder takes all of an unfinished piece.
    while taken < body.len() && !decoder.is_done() {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        let size = if seed == 0 {
            body.len()
        } else {
            (state % 64 + 1) as usize
        };
        let piece = &body[taken..body.len().min(taken + size)];
        let used = match decoder.decode(piece, &mut out) {
            Ok(used) => used,
            Err(error) => return (Err(error), pieces + 1),
        };
        pieces += 1;
        assert!(
            used <= piece.len(),
            "the decoder took more than it was given"
        );
        if !decoder.is_done() {
            assert_eq!(used, piece.len(), "an unfinished body takes every byte");
        }
        taken += used;
    }
    assert!(
        out.len() <= taken,
        "a chunked body decodes to no more than its bytes"
    );
    (Ok((out, taken, decoder.is_done())), pieces)
}

/// The first byte seeds the pieces. When its low bit is set, the rest is cut into chunks that
/// `write_chunk` writes, and the decoder must read back their bytes.
pub fn check_chunked(data: &[u8], counts: &mut Counts) {
    let Some((&seed, rest)) = data.split_first() else {
        return;
    };
    let written;
    let body = if seed & 1 == 1 {
        written = write_chunks(rest);
        written.0.as_slice()
    } else {
        written = (Vec::new(), Vec::new());
        rest
    };
    let expected = model::decode(body);
    let (whole, _) = decode_in_pieces(body, 0);
    let (pieces, count) = decode_in_pieces(body, seed);
    let shown = String::from_utf8_lossy(body);
    assert_eq!(whole, expected, "{shown:?} in one piece");
    assert_eq!(pieces, expected, "{shown:?} in pieces from seed {seed}");
    if seed & 1 == 1 {
        assert_eq!(
            expected,
            Ok((written.1, body.len(), true)),
            "{shown:?} as written"
        );
    }
    if count > 1 {
        counts.hit("chunked in several pieces");
    }
    counts.hit(match expected {
        Ok((_, _, true)) => "chunked done",
        Ok(_) => "chunked partial",
        Err(_) => "chunked refused",
    });
    counts.inputs += 1;
}

/// The chunked body that writes `data` in chunks whose sizes the bytes of `data` give, and the
/// data it carries.
fn write_chunks(data: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let mut body = Vec::new();
    let mut carried = Vec::new();
    let mut rest = data;
    // Bound: each turn takes at least the size byte of `rest`.
    while let Some((&size, tail)) = rest.split_first() {
        let piece = &tail[..usize::from(size).min(tail.len())];
        write_chunk(&mut body, piece);
        carried.extend_from_slice(piece);
        rest = &tail[piece.len()..];
    }
    write_last_chunk(&mut body);
    (body, carried)
}
