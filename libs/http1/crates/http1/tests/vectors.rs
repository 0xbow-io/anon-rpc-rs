use http1::{
    AwaitingHead, Body, BodyEnd, BodyError, BodyFraming, CHUNK_LINE_BYTES_MAX, ChunkedDecoder,
    ChunkedError, EXTENSION_BYTES_MAX, HEAD_BYTES_MAX, HEADERS_MAX, HeadError, HeadRead,
    REQUEST_HEADERS_MAX, RequestError, TRAILER_BYTES_MAX, TRAILER_FIELDS_MAX, framing, parse_head,
    write_chunk, write_last_chunk, write_request_head,
};

type Headers<'a> = &'a [(&'a str, &'a [u8])];

const HEADS: &[(&[u8], u8, u16, Headers<'_>, usize)] = &[
    (b"HTTP/1.1 200 OK\r\n\r\n", 1, 200, &[], 19),
    (b"HTTP/1.0 404 Not Found\r\nContent-Length: 5\r\n\r\nhello", 0, 404, &[("content-length", b"5")], 45),
    (b"HTTP/1.1 200 OK\nA: b\n\n", 1, 200, &[("a", b"b")], 22),
    (b"HTTP/1.1 200\r\n\r\n", 1, 200, &[], 16),
    (b"HTTP/1.1 200\n\n", 1, 200, &[], 14),
    (b"HTTP/1.1 200 \r\n\r\n", 1, 200, &[], 17),
    (b"\r\n\nHTTP/1.1 204 No Content\r\n\r\n", 1, 204, &[], 30),
    (b"HTTP/1.1 200 \xe9t\xe9\r\n\r\n", 1, 200, &[], 20),
    (b"HTTP/1.1 200 a\tb\r\n\r\n", 1, 200, &[], 20),
    (b"HTTP/1.1 999 X\r\n\r\n", 1, 999, &[], 18),
    (b"HTTP/1.1 200 OK\r\nX-Obs: \xff\xfe\x80\r\n\r\n", 1, 200, &[("x-obs", b"\xff\xfe\x80")], 31),
    (b"HTTP/1.1 200 OK\r\nX:  a b \t\r\n\r\n", 1, 200, &[("x", b"a b")], 30),
    (b"HTTP/1.1 200 OK\r\nX:\r\nY: \r\nZ:\t\n\r\n", 1, 200, &[("x", b""), ("y", b""), ("z", b"")], 32),
    (b"HTTP/1.1 200 OK\r\nContent-TYPE: text/plain\r\nSet-Cookie: a=1\r\nSet-Cookie: b=2\r\n\r\n", 1, 200,
        &[("content-type", b"text/plain"), ("set-cookie", b"a=1"), ("set-cookie", b"b=2")], 79),
    (b"HTTP/1.1 200 OK\r\n!#$%&'*+-.^_`|~09az: v\r\n\r\n", 1, 200, &[("!#$%&'*+-.^_`|~09az", b"v")], 43),
    (b"HTTP/1.1 200 OK\r\nX: a:b \"c\"\r\n\r\nrest", 1, 200, &[("x", b"a:b \"c\"")], 31),
    (b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\n\r\n", 1, 100, &[], 25),
];

const PARTIAL: &[&[u8]] = &[
    b"",
    b"\r\n",
    b"\n\n",
    b"H",
    b"HTTP/1.",
    b"HTTP/1.1",
    b"HTTP/1.1 ",
    b"HTTP/1.1 20",
    b"HTTP/1.1 200",
    b"HTTP/1.1 200 OK",
    b"HTTP/1.1 200 OK\r",
    b"HTTP/1.1 200 OK\r\n",
    b"HTTP/1.1 200 OK\r\nA",
    b"HTTP/1.1 200 OK\r\nA:",
    b"HTTP/1.1 200 OK\r\nA: b",
    b"HTTP/1.1 200 OK\r\nA: b\r\n",
    b"HTTP/1.1 200 OK\r\nA: b\r\n\r",
    b"HTTP/1.1 099 X\r\n",
];

const MALFORMED: &[(&[u8], HeadError)] = &[
    (b"HTTP/2.0 200 OK\r\n\r\n", HeadError::Version),
    (b"HTTP/1.2 200 OK\r\n\r\n", HeadError::Version),
    (b"http/1.1 200 OK\r\n\r\n", HeadError::Version),
    (b"HTTP/1.x", HeadError::Version),
    (b"HTTX", HeadError::Version),
    (b"HTTP/1.1\t200 OK\r\n\r\n", HeadError::Version),
    (b"\rHTTP/1.1 200 OK\r\n\r\n", HeadError::Header),
    (b"HTTP/1.1  200 OK\r\n\r\n", HeadError::Status),
    (b"HTTP/1.1 20 OK\r\n\r\n", HeadError::Status),
    (b"HTTP/1.1 2000 OK\r\n\r\n", HeadError::Status),
    (b"HTTP/1.1 099 X\r\n\r\n", HeadError::Status),
    (b"HTTP/1.1 000\r\n\r\n", HeadError::Status),
    (b"HTTP/1.1 200 OK\rX", HeadError::Status),
    (b"HTTP/1.1 200\rX", HeadError::Status),
    (b"HTTP/1.1 200 O\x00K\r\n\r\n", HeadError::Status),
    (b"HTTP/1.1 200 O\x7fK\r\n\r\n", HeadError::Status),
    (b"HTTP/1.1 200 OK\r\nA b: c\r\n\r\n", HeadError::Header),
    (b"HTTP/1.1 200 OK\r\nA : c\r\n\r\n", HeadError::Header),
    (b"HTTP/1.1 200 OK\r\n: c\r\n\r\n", HeadError::Header),
    (b"HTTP/1.1 200 OK\r\nA\r\n\r\n", HeadError::Header),
    (
        b"HTTP/1.1 200 OK\r\nA: b\r\n folded\r\n\r\n",
        HeadError::Header,
    ),
    (b"HTTP/1.1 200 OK\r\nA: b\x00c\r\n\r\n", HeadError::Header),
    (b"HTTP/1.1 200 OK\r\nA: b\x7f\r\n\r\n", HeadError::Header),
    (b"HTTP/1.1 200 OK\r\nA: b\rc\r\n\r\n", HeadError::Header),
    (b"HTTP/1.1 200 OK\r\nA: \x01\r\n\r\n", HeadError::Header),
    (b"HTTP/1.1 200 OK\r\nA:\rb\r\n\r\n", HeadError::Header),
    (b"HTTP/1.1 200 OK\r\nA: b\r\n\rX", HeadError::Header),
    (b"HTTP/1.1 200 OK\r\n\xe9: b\r\n\r\n", HeadError::Header),
];

#[test]
fn heads() {
    for &(bytes, minor_version, status, headers, taken) in HEADS {
        let shown = String::from_utf8_lossy(bytes);
        let (head, used) = parse_head(bytes)
            .unwrap_or_else(|error| panic!("{shown:?}: {error:?}"))
            .unwrap_or_else(|| panic!("{shown:?} is partial"));
        let read: Vec<(&str, &[u8])> = head.headers().collect();
        let indexed: Vec<(&str, &[u8])> = (0..head.header_count())
            .map(|at| head.header(at).unwrap())
            .collect();
        assert_eq!(indexed, read, "{shown:?}");
        assert_eq!(head.header(head.header_count()), None, "{shown:?}");
        assert_eq!(
            (head.minor_version, head.status, read.as_slice(), used),
            (minor_version, status, headers, taken),
            "{shown:?}"
        );
        for cut in 0..taken {
            assert_eq!(
                parse_head(&bytes[..cut]),
                Ok(None),
                "{shown:?} cut at {cut}"
            );
        }
    }
    for bytes in PARTIAL {
        assert_eq!(
            parse_head(bytes),
            Ok(None),
            "{:?}",
            String::from_utf8_lossy(bytes)
        );
    }
    for &(bytes, error) in MALFORMED {
        assert_eq!(
            parse_head(bytes),
            Err(error),
            "{:?}",
            String::from_utf8_lossy(bytes)
        );
    }
}

fn head_of_size(total: usize) -> Vec<u8> {
    let mut head = b"HTTP/1.1 200 OK\r\nX: ".to_vec();
    head.resize(total - 4, b'a');
    head.extend_from_slice(b"\r\n\r\n");
    head
}

#[test]
fn head_bounds() {
    let largest = head_of_size(HEAD_BYTES_MAX);
    assert_eq!(
        parse_head(&largest).map(|head| head.map(|(_, used)| used)),
        Ok(Some(HEAD_BYTES_MAX))
    );
    let larger = head_of_size(HEAD_BYTES_MAX + 1);
    assert_eq!(parse_head(&larger), Err(HeadError::TooLarge));
    assert_eq!(parse_head(&larger[..HEAD_BYTES_MAX - 1]), Ok(None));
    assert_eq!(
        parse_head(&larger[..HEAD_BYTES_MAX]),
        Err(HeadError::TooLarge)
    );

    let mut many = b"HTTP/1.1 200 OK\r\n".to_vec();
    for index in 0..HEADERS_MAX {
        many.extend_from_slice(format!("h{index}: v\r\n").as_bytes());
    }
    let mut most = many.clone();
    most.extend_from_slice(b"\r\n");
    let parsed = parse_head(&most)
        .ok()
        .flatten()
        .map(|(head, _)| head.headers().len());
    assert_eq!(parsed, Some(HEADERS_MAX));
    many.extend_from_slice(b"one: more\r\n");
    assert_eq!(parse_head(&many[..many.len() - 1]), Ok(None));
    assert_eq!(parse_head(&many), Err(HeadError::TooLarge));
}

#[test]
fn interim_responses() {
    let bytes = b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\nLink: </a>\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok";
    let mut rest = &bytes[..];
    let mut statuses = Vec::new();
    // Bound: each turn takes an interim head's bytes, and the bytes end.
    let final_head = loop {
        let (head, used) = parse_head(rest).expect("a head").expect("a whole head");
        rest = &rest[used..];
        statuses.push(head.status);
        if !head.is_interim() {
            break head;
        }
    };
    assert_eq!(statuses, [100, 103, 200]);
    assert_eq!(
        framing(&final_head, false),
        Ok((BodyFraming::Length(2), true))
    );
    assert_eq!(rest, b"ok");
    for (status, interim) in [
        (100, true),
        (101, false),
        (102, true),
        (199, true),
        (200, false),
        (204, false),
    ] {
        let bytes = format!("HTTP/1.1 {status} X\r\n\r\n");
        let head = parse_head(bytes.as_bytes())
            .ok()
            .flatten()
            .map(|(head, _)| head);
        assert_eq!(
            head.map(|head| head.is_interim()),
            Some(interim),
            "{status}"
        );
    }
}

type Framed = Result<(BodyFraming, bool), HeadError>;

const FRAMINGS: &[(&[u8], bool, Framed)] = &[
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8\r\n\r\n", false, Ok((BodyFraming::Length(8), true))),
    (b"HTTP/1.0 200 OK\r\nContent-Length: 8\r\n\r\n", false, Ok((BodyFraming::Length(8), false))),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n", false, Ok((BodyFraming::Length(0), true))),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8\r\n\r\n", true, Ok((BodyFraming::Empty, true))),
    (b"HTTP/1.1 204 No Content\r\nContent-Length: 8\r\n\r\n", false, Ok((BodyFraming::Empty, true))),
    (b"HTTP/1.1 304 Not Modified\r\nTransfer-Encoding: chunked\r\n\r\n", false, Ok((BodyFraming::Empty, true))),
    (b"HTTP/1.1 100 Continue\r\nContent-Length: x\r\n\r\n", false, Ok((BodyFraming::Empty, true))),
    (b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n\r\n", false, Ok((BodyFraming::Empty, false))),
    (b"HTTP/1.1 200 OK\r\n\r\n", false, Ok((BodyFraming::UntilClose, false))),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8, 8\r\n\r\n", false, Ok((BodyFraming::Length(8), true))),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8\r\ncontent-length: 8\r\n\r\n", false, Ok((BodyFraming::Length(8), true))),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8 ,\t8\r\n\r\n", false, Ok((BodyFraming::Length(8), true))),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 007\r\n\r\n", false, Ok((BodyFraming::Length(7), true))),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8, 10\r\n\r\n", false, Err(HeadError::ContentLength)),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8\r\nContent-Length: 10\r\n\r\n", false, Err(HeadError::ContentLength)),
    (b"HTTP/1.1 200 OK\r\nContent-Length: +8\r\n\r\n", false, Err(HeadError::ContentLength)),
    (b"HTTP/1.1 200 OK\r\nContent-Length: -1\r\n\r\n", false, Err(HeadError::ContentLength)),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 0x10\r\n\r\n", false, Err(HeadError::ContentLength)),
    (b"HTTP/1.1 200 OK\r\nContent-Length:\r\n\r\n", false, Err(HeadError::ContentLength)),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8,\r\n\r\n", false, Err(HeadError::ContentLength)),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8\xff\r\n\r\n", false, Err(HeadError::ContentLength)),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 18446744073709551613\r\n\r\n", false, Ok((BodyFraming::Length(u64::MAX - 2), true))),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 18446744073709551614\r\n\r\n", false, Err(HeadError::TooLarge)),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 18446744073709551616\r\n\r\n", false, Err(HeadError::ContentLength)),
    (b"HTTP/1.1 200 OK\r\nContent-Length: 8\r\nContent-Length: x\r\n\r\n", true, Ok((BodyFraming::Empty, true))),
    (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n", false, Ok((BodyFraming::Chunked, true))),
    (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: CHUNKED\r\n\r\n", false, Ok((BodyFraming::Chunked, true))),
    (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n", false, Ok((BodyFraming::Chunked, true))),
    (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked, gzip\r\n\r\n", false, Ok((BodyFraming::UntilClose, false))),
    (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked,\r\n\r\n", false, Ok((BodyFraming::UntilClose, false))),
    (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\nTransfer-Encoding: chunked\r\n\r\n", false, Ok((BodyFraming::Chunked, true))),
    (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: gzip\r\n\r\n", false, Ok((BodyFraming::UntilClose, false))),
    (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: \xffchunked\r\n\r\n", false, Ok((BodyFraming::UntilClose, false))),
    (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 8\r\n\r\n", false, Ok((BodyFraming::Chunked, true))),
    (b"HTTP/1.1 200 OK\r\nContent-Length: x\r\nTransfer-Encoding: chunked\r\n\r\n", false, Ok((BodyFraming::Chunked, true))),
    (b"HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n", false, Err(HeadError::TransferEncoding)),
    (b"HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n", true, Ok((BodyFraming::Empty, false))),
    (b"HTTP/1.0 204 No Content\r\nTransfer-Encoding: chunked\r\n\r\n", false, Ok((BodyFraming::Empty, false))),
    (b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 1\r\n\r\n", false, Ok((BodyFraming::Length(1), false))),
    (b"HTTP/1.1 200 OK\r\nConnection: Keep-Alive, CLOSE\r\nContent-Length: 1\r\n\r\n", false, Ok((BodyFraming::Length(1), false))),
    (b"HTTP/1.1 200 OK\r\nConnection: closed\r\nContent-Length: 1\r\n\r\n", false, Ok((BodyFraming::Length(1), true))),
    (b"HTTP/1.1 200 OK\r\nConnection: close\r\nConnection: keep-alive\r\nContent-Length: 1\r\n\r\n", false, Ok((BodyFraming::Length(1), false))),
    (b"HTTP/1.0 200 OK\r\nConnection: keep-alive\r\nContent-Length: 1\r\n\r\n", false, Ok((BodyFraming::Length(1), true))),
    (b"HTTP/1.0 200 OK\r\nConnection: keep-alive\r\nConnection: close\r\nContent-Length: 1\r\n\r\n", false, Ok((BodyFraming::Length(1), false))),
    (b"HTTP/1.0 200 OK\r\nConnection: upgrade, keep-alive\r\nContent-Length: 1\r\n\r\n", false, Ok((BodyFraming::Length(1), true))),
    (b"HTTP/1.0 200 OK\r\nConnection: keep-alive\xff\r\nContent-Length: 1\r\n\r\n", false, Ok((BodyFraming::Length(1), false))),
    (b"HTTP/1.0 200 OK\r\nConnection: keep-alive\r\n\r\n", false, Ok((BodyFraming::UntilClose, false))),
    (b"HTTP/1.0 304 Not Modified\r\nConnection: keep-alive\r\n\r\n", false, Ok((BodyFraming::Empty, true))),
];

#[test]
fn framings() {
    for &(bytes, request_is_head, expected) in FRAMINGS {
        let shown = String::from_utf8_lossy(bytes);
        let (head, _) = parse_head(bytes).expect("a head").expect("a whole head");
        assert_eq!(
            framing(&head, request_is_head),
            expected,
            "{shown:?} after HEAD: {request_is_head}"
        );
    }
}

const CHUNKED: &[(&[u8], &[u8], usize, bool)] = &[
    (
        b"4\r\nWiki\r\n5\r\npedia\r\n0\r\n\r\n",
        b"Wikipedia",
        24,
        true,
    ),
    (
        b"3;a=b\r\nabc\r\n0 ;x\r\nT: 1\r\n\r\nNEXT",
        b"abc",
        26,
        true,
    ),
    (b"0\r\n\r\n", b"", 5, true),
    (b"0\r\n\r\nHTTP/1.1 200 OK\r\n", b"", 5, true),
    (
        b"A\r\n0123456789\r\na\r\n0123456789\r\n0\r\n\r\n",
        b"01234567890123456789",
        35,
        true,
    ),
    (b"0000000000000003\r\nabc\r\n0\r\n\r\n", b"abc", 28, true),
    (
        b"1 \t; a \t= \"q\\\"\\\x80\" ;b;c=d\r\na\r\n0\r\n\r\n",
        b"a",
        34,
        true,
    ),
    (b"1;a\r\na\r\n0;b=\"\"\r\n\r\n", b"a", 18, true),
    (b"1 \t\r\na\r\n0;a \r\n\r\n", b"a", 16, true),
    (b"1;a=b \r\na\r\n0;c=\"d\"\t\r\n\r\n", b"a", 23, true),
    (b"0\r\nA: 1\r\nB: 2\r\n\r\n", b"", 17, true),
    (b"0\r\nA:\r\nB:\t\x80 2 \r\n\r\n", b"", 18, true),
    (b"5\r\nhel", b"hel", 6, false),
    (b"5\r\nhello\r\n", b"hello", 10, false),
    (b"ffffffffffffffff\r\nab", b"ab", 20, false),
    (b"0\r\nT: 1\r\n", b"", 9, false),
];

const NOT_CHUNKED: &[&[u8]] = &[
    b"\r\n",
    b"1x\r\n",
    b"x\r\n",
    b";\r\n",
    b" 1\r\n",
    b"-1\r\n",
    b"10000000000000000\r\n",
    b"00000000000000000\r\n",
    b"1\r\nab",
    b"1\r\na\rb",
    b"1\r\na\r\r",
    b"1\r\na\n\n",
    b"0\n\n",
    b"1\na\r\n",
    b"1\r\na\n0\r\n\r\n",
    b"1\rx",
    b"1\tx\r\n",
    b"1 ;\r\n",
    b"1; a=\r\n",
    b"1\r;\r\n",
    b"1;\r\n",
    b"1; \r\n",
    b"1;a=\r\n",
    b"1;a=b\"\r\n",
    b"1;a=\"b\r\n",
    b"1;a=\"b\"c\r\n",
    b"1;a=\"\x7f\"\r\n",
    b"1;a=\"\\\n\"\r\n",
    b"1;a\x00\r\n",
    b"1;a\n",
    b"1;=b\r\n",
    b"1;a=b=c\r\n",
    b"0\r\nA: 1\n",
    b"0\r\nA: 1\r\n\n",
    b"0\r\nA: 1\r\n\r\r\n",
    b"0\r\n\r\r",
    b"0\r\nA 1\r\n",
    b"0\r\n: 1\r\n",
    b"0\r\n A: 1\r\n",
    b"0\r\nA: \x7f\r\n",
    b"0\r\nA: 1\rB\r\n",
];

fn decode_in(bytes: &[u8], piece: usize) -> Result<(Vec<u8>, usize, bool), ChunkedError> {
    let mut decoder = ChunkedDecoder::new();
    let mut out = Vec::new();
    let mut taken = 0;
    for part in bytes.chunks(piece) {
        let used = decoder.decode(part, &mut out)?;
        taken += used;
        if decoder.is_done() {
            break;
        }
        assert_eq!(used, part.len(), "an unfinished body takes every byte");
    }
    Ok((out, taken, decoder.is_done()))
}

#[test]
fn chunked_bodies() {
    for &(bytes, data, taken, done) in CHUNKED {
        let shown = String::from_utf8_lossy(bytes);
        for piece in 1..=bytes.len().max(1) {
            assert_eq!(
                decode_in(bytes, piece),
                Ok((data.to_vec(), taken, done)),
                "{shown:?} in {piece}"
            );
        }
    }
    for &bytes in NOT_CHUNKED {
        let shown = String::from_utf8_lossy(bytes);
        for piece in 1..=bytes.len() {
            assert_eq!(
                decode_in(bytes, piece),
                Err(ChunkedError),
                "{shown:?} in {piece}"
            );
        }
    }
    let mut done = ChunkedDecoder::new();
    assert_eq!(done.decode(b"0\r\n\r\n", &mut Vec::new()), Ok(5));
    assert_eq!(done.decode(b"more", &mut Vec::new()), Ok(0));
}

#[test]
fn chunked_bounds() {
    let line_bytes = usize::try_from(CHUNK_LINE_BYTES_MAX).expect("a length");
    let trailer_bytes = usize::try_from(TRAILER_BYTES_MAX).expect("a length");
    let extension_bytes = usize::try_from(EXTENSION_BYTES_MAX).expect("a length");
    let fields = usize::try_from(TRAILER_FIELDS_MAX).expect("a count");
    let line = |bytes: usize| {
        let mut line = b"1;".to_vec();
        line.resize(bytes - 2, b'x');
        line.extend_from_slice(b"\r\na\r\n0\r\n\r\n");
        line
    };
    assert_eq!(
        decode_in(&line(line_bytes), 7).map(|(data, _, done)| (data, done)),
        Ok((b"a".to_vec(), true))
    );
    assert_eq!(decode_in(&line(line_bytes + 1), 7), Err(ChunkedError));
    let extensions = |bytes: usize| {
        let mut body = Vec::new();
        let mut left = bytes;
        while left > 0 {
            let take = left.min(1_000);
            body.extend_from_slice(b"1;");
            body.resize(body.len() + take, b'x');
            body.extend_from_slice(b"\r\na\r\n");
            left -= take;
        }
        body.extend_from_slice(b"0\r\n\r\n");
        body
    };
    assert_eq!(
        decode_in(&extensions(extension_bytes), 7).map(|(_, _, done)| done),
        Ok(true)
    );
    assert_eq!(
        decode_in(&extensions(extension_bytes + 1), 7),
        Err(ChunkedError)
    );
    let trailer = |bytes: usize| {
        let mut body = b"0\r\nT: ".to_vec();
        body.resize(bytes - 1, b'x');
        body.extend_from_slice(b"\r\n\r\n");
        body
    };
    assert_eq!(
        decode_in(&trailer(trailer_bytes), 7).map(|(_, taken, done)| (taken, done)),
        Ok((3 + trailer_bytes, true))
    );
    assert_eq!(decode_in(&trailer(trailer_bytes + 1), 7), Err(ChunkedError));
    let lines = |count: usize| {
        let mut body = b"0\r\n".to_vec();
        for _ in 0..count {
            body.extend_from_slice(b"T: 1\r\n");
        }
        body.extend_from_slice(b"\r\n");
        body
    };
    assert_eq!(
        decode_in(&lines(fields), 7).map(|(_, _, done)| done),
        Ok(true)
    );
    assert_eq!(decode_in(&lines(fields + 1), 7), Err(ChunkedError));
}

#[test]
fn request_heads() {
    let mut out = Vec::new();
    let headers: Headers<'_> = &[
        ("Host", b"example.com"),
        ("X-Obs", b"\x80\tz"),
        ("Empty", b""),
    ];
    assert_eq!(
        write_request_head(&mut out, "POST", "/rpc?a=1", headers),
        Ok(())
    );
    assert_eq!(
        out,
        b"POST /rpc?a=1 HTTP/1.1\r\nHost: example.com\r\nX-Obs: \x80\tz\r\nEmpty: \r\n\r\n"
    );
    out.clear();
    assert_eq!(
        write_request_head(&mut out, "GET", "http://a.example/", &[]),
        Ok(())
    );
    assert_eq!(out, b"GET http://a.example/ HTTP/1.1\r\n\r\n");

    let refused: &[(&str, &str, Headers<'_>, RequestError)] = &[
        ("", "/", &[], RequestError::Method),
        ("G T", "/", &[], RequestError::Method),
        ("GET\r\n", "/", &[], RequestError::Method),
        ("GET", "", &[], RequestError::Target),
        ("GET", "/a b", &[], RequestError::Target),
        ("GET", "/\r\nX: y", &[], RequestError::Target),
        ("GET", "/\0", &[], RequestError::Target),
        ("GET", "/\x7f", &[], RequestError::Target),
        ("GET", "/\u{e9}", &[], RequestError::Target),
        ("GET", "/", &[("", b"v")], RequestError::HeaderName),
        ("GET", "/", &[("A:B", b"v")], RequestError::HeaderName),
        ("GET", "/", &[("A B", b"v")], RequestError::HeaderName),
        (
            "GET",
            "/",
            &[("A", b"a\r\nB: c")],
            RequestError::HeaderValue,
        ),
        ("GET", "/", &[("A", b"a\nb")], RequestError::HeaderValue),
        ("GET", "/", &[("A", b"a\0")], RequestError::HeaderValue),
        ("GET", "/", &[("A", b"\x7f")], RequestError::HeaderValue),
        ("GET", "/", &[("A", b"\x1b")], RequestError::HeaderValue),
    ];
    for &(method, target, headers, error) in refused {
        let mut out = b"kept".to_vec();
        assert_eq!(
            write_request_head(&mut out, method, target, headers),
            Err(error),
            "{method:?} {target:?} {headers:?}"
        );
        assert_eq!(out, b"kept");
    }
    let many: Vec<(&str, &[u8])> = vec![("A", b"v"); REQUEST_HEADERS_MAX + 1];
    assert_eq!(
        write_request_head(&mut Vec::new(), "GET", "/", &many),
        Err(RequestError::TooManyHeaders)
    );
    assert_eq!(
        write_request_head(&mut Vec::new(), "GET", "/", &many[1..]),
        Ok(())
    );
}

#[test]
fn request_chunks() {
    let cases: &[(usize, &[u8])] = &[
        (1, b"1"),
        (5, b"5"),
        (10, b"A"),
        (26, b"1A"),
        (255, b"FF"),
        (4096, b"1000"),
        (65_535, b"FFFF"),
    ];
    for &(length, size) in cases {
        let data = vec![b'd'; length];
        let mut out = Vec::new();
        write_chunk(&mut out, &data);
        let mut expected = size.to_vec();
        expected.extend_from_slice(b"\r\n");
        expected.extend_from_slice(&data);
        expected.extend_from_slice(b"\r\n");
        assert_eq!(out, expected, "{length}");
    }
    let mut out = Vec::new();
    write_chunk(&mut out, b"");
    assert_eq!(out, b"");
    write_chunk(&mut out, b"hello ");
    write_chunk(&mut out, b"");
    write_chunk(&mut out, b"world");
    write_last_chunk(&mut out);
    assert_eq!(out, b"6\r\nhello \r\n5\r\nworld\r\n0\r\n\r\n");
    assert_eq!(
        decode_in(&out, 3),
        Ok((b"hello world".to_vec(), out.len(), true))
    );
}

fn read_response(
    method: &str,
    bytes: &[u8],
    piece: usize,
) -> (u16, Vec<u8>, Result<BodyEnd, BodyError>, usize) {
    let mut reader = AwaitingHead::for_method(method);
    let mut at = 0;
    // Bound: each turn takes a head's bytes or returns, and the bytes end.
    let (status, mut body) = loop {
        match reader.read(&bytes[at..]).expect("a head") {
            HeadRead::More(_) => panic!("a complete response reads as more"),
            HeadRead::Interim { next, used_bytes } => {
                reader = next;
                at += used_bytes;
            }
            HeadRead::Final {
                head,
                body,
                used_bytes,
            } => {
                at += used_bytes;
                break (head.status, body);
            }
        }
    };
    let mut out = Vec::new();
    // Bound: each turn takes a piece's bytes or returns, and the bytes end.
    loop {
        let rest = match body {
            Body::Done(end) => return (status, out, Ok(end), bytes.len() - at),
            Body::More(rest) => rest,
        };
        if at == bytes.len() {
            return (status, out, rest.close(), 0);
        }
        let end = bytes.len().min(at + piece);
        match rest.read(&bytes[at..end], &mut out) {
            Ok((next, used)) => {
                at += used;
                body = next;
            }
            Err(error) => return (status, out, Err(error), bytes.len() - at),
        }
    }
}

type Read<'a> = (
    &'a str,
    &'a [u8],
    u16,
    &'a [u8],
    Result<BodyEnd, BodyError>,
    usize,
);

const KEEP: Result<BodyEnd, BodyError> = Ok(BodyEnd { keep_alive: true });
const CLOSE: Result<BodyEnd, BodyError> = Ok(BodyEnd { keep_alive: false });

const RESPONSES: &[Read<'_>] = &[
    (
        "GET",
        b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\nLink: </a>\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhelloHTTP/1.1",
        200,
        b"hello",
        KEEP,
        8,
    ),
    (
        "HEAD",
        b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nHTTP/1.1",
        200,
        b"",
        KEEP,
        8,
    ),
    (
        "GET",
        b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n",
        200,
        b"",
        KEEP,
        0,
    ),
    (
        "GET",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n2;x=y\r\nde\r\n0\r\nA: b\r\n\r\nnext",
        200,
        b"abcde",
        KEEP,
        4,
    ),
    (
        "GET",
        b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 2\r\n\r\nhi",
        200,
        b"hi",
        CLOSE,
        0,
    ),
    (
        "GET",
        b"HTTP/1.1 200 OK\r\n\r\nuntil the close",
        200,
        b"until the close",
        CLOSE,
        0,
    ),
    (
        "GET",
        b"HTTP/1.0 200 OK\r\nConnection: keep-alive\r\nContent-Length: 1\r\n\r\nx",
        200,
        b"x",
        KEEP,
        0,
    ),
    (
        "GET",
        b"HTTP/1.1 204 No Content\r\nContent-Length: 3\r\n\r\nabc",
        204,
        b"",
        KEEP,
        3,
    ),
    (
        "GET",
        b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: x\r\n\r\nframes",
        101,
        b"",
        CLOSE,
        6,
    ),
    (
        "GET",
        b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nabc",
        200,
        b"abc",
        Err(BodyError::Truncated),
        0,
    ),
    (
        "GET",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n",
        200,
        b"abc",
        Err(BodyError::Truncated),
        0,
    ),
];

#[test]
fn responses() {
    for &(method, bytes, status, data, end, left) in RESPONSES {
        for piece in 1..=bytes.len() {
            let shown = String::from_utf8_lossy(bytes);
            let read = read_response(method, bytes, piece);
            assert_eq!(
                read,
                (status, data.to_vec(), end, left),
                "{shown:?} in {piece}"
            );
        }
    }
}

#[test]
fn response_reader_refusals() {
    let reader = AwaitingHead::for_method("GET");
    let partial = reader.read(b"HTTP/1.1 200 OK\r\nContent-Len");
    assert!(matches!(partial, Ok(HeadRead::More(next)) if next == reader));
    let conflict = b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\n";
    assert_eq!(reader.read(conflict).err(), Some(HeadError::ContentLength));
    assert_eq!(
        reader.read(b"HTTP/2 200\r\n\r\n").err(),
        Some(HeadError::Version)
    );
    let broken = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\n";
    let (_, _, end, _) = read_response("GET", broken, broken.len());
    assert_eq!(end, Err(BodyError::Chunked(ChunkedError)));
}

fn body_of(head: &[u8]) -> Body {
    match AwaitingHead::for_method("GET").read(head).expect("a head") {
        HeadRead::Final { body, .. } => body,
        other => panic!("{other:?} is not a final head"),
    }
}

#[test]
fn unframed_takes_match_reads() {
    let Body::More(length) = body_of(b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n") else {
        panic!("a length body goes on");
    };
    assert_eq!(length.unframed_bytes(), Some(10));
    let Body::More(rest) = length.clone().took(4) else {
        panic!("six bytes are left");
    };
    assert_eq!(rest.unframed_bytes(), Some(6));
    assert_eq!(rest.took(6).clone_end(), Some(BodyEnd { keep_alive: true }));
    let mut out = Vec::new();
    let (read, used) = length.read(b"0123456789", &mut out).expect("a body");
    assert_eq!((used, out.len()), (10, 10));
    assert_eq!(read.clone_end(), Some(BodyEnd { keep_alive: true }));

    let Body::More(until_close) = body_of(b"HTTP/1.0 200 OK\r\n\r\n") else {
        panic!("a body until the close goes on");
    };
    assert_eq!(until_close.unframed_bytes(), Some(u64::MAX));
    let Body::More(still) = until_close.took(1 << 20) else {
        panic!("a body until the close goes on after any take");
    };
    assert_eq!(still.close(), Ok(BodyEnd { keep_alive: false }));

    let Body::More(chunked) = body_of(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
    else {
        panic!("a chunked body goes on");
    };
    assert_eq!(chunked.unframed_bytes(), None);
}

trait CloneEnd {
    fn clone_end(&self) -> Option<BodyEnd>;
}

impl CloneEnd for Body {
    fn clone_end(&self) -> Option<BodyEnd> {
        match self {
            Body::Done(end) => Some(*end),
            Body::More(_) => None,
        }
    }
}
