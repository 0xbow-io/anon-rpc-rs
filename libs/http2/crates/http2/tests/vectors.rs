use http2::hpack::{Decoder, Encoder, HpackError, Indexing, copied_bytes_max};
use http2::{
    BodySent, Connection, ErrorCode, Event, Fields, HEADER_LIST_BYTES_MAX, OpenError, Opened,
    Request, RequestError, SPARE_FIELDS_BYTES_MAX, StreamError, Violation,
};

fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text.bytes().filter(u8::is_ascii_hexdigit).collect();
    digits
        .chunks(2)
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

type Lines<'a> = &'a [(&'a str, &'a str)];

fn lines(fields: &Fields) -> Vec<(String, String)> {
    fields
        .iter()
        .map(|(name, value)| {
            (
                String::from_utf8(name.to_vec()).unwrap(),
                String::from_utf8(value.to_vec()).unwrap(),
            )
        })
        .collect()
}

fn owned(expected: Lines<'_>) -> Vec<(String, String)> {
    expected
        .iter()
        .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
        .collect()
}

fn table(decoder: &Decoder) -> Vec<(String, String)> {
    (0..decoder.table_entries())
        .map(|back| {
            let (name, value) = decoder.table_entry(62 + back).unwrap();
            (
                String::from_utf8(name.to_vec()).unwrap(),
                String::from_utf8(value.to_vec()).unwrap(),
            )
        })
        .collect()
}

struct Block<'a> {
    hex: &'a str,
    fields: Lines<'a>,
    table: Lines<'a>,
    size: usize,
}

const C2: &[Block<'_>] = &[
    Block {
        hex: "400a 6375 7374 6f6d 2d6b 6579 0d63 7573 746f 6d2d 6865 6164 6572",
        fields: &[("custom-key", "custom-header")],
        table: &[("custom-key", "custom-header")],
        size: 55,
    },
    Block {
        hex: "040c 2f73 616d 706c 652f 7061 7468",
        fields: &[(":path", "/sample/path")],
        table: &[],
        size: 0,
    },
    Block {
        hex: "1008 7061 7373 776f 7264 0673 6563 7265 74",
        fields: &[("password", "secret")],
        table: &[],
        size: 0,
    },
    Block {
        hex: "82",
        fields: &[(":method", "GET")],
        table: &[],
        size: 0,
    },
];

const REQUEST_1: Lines<'_> = &[
    (":method", "GET"),
    (":scheme", "http"),
    (":path", "/"),
    (":authority", "www.example.com"),
];
const REQUEST_2: Lines<'_> = &[
    (":method", "GET"),
    (":scheme", "http"),
    (":path", "/"),
    (":authority", "www.example.com"),
    ("cache-control", "no-cache"),
];
const REQUEST_3: Lines<'_> = &[
    (":method", "GET"),
    (":scheme", "https"),
    (":path", "/index.html"),
    (":authority", "www.example.com"),
    ("custom-key", "custom-value"),
];
const TABLE_1: Lines<'_> = &[(":authority", "www.example.com")];
const TABLE_2: Lines<'_> = &[
    ("cache-control", "no-cache"),
    (":authority", "www.example.com"),
];
const TABLE_3: Lines<'_> = &[
    ("custom-key", "custom-value"),
    ("cache-control", "no-cache"),
    (":authority", "www.example.com"),
];

const C3: &[Block<'_>] = &[
    Block {
        hex: "8286 8441 0f77 7777 2e65 7861 6d70 6c65 2e63 6f6d",
        fields: REQUEST_1,
        table: TABLE_1,
        size: 57,
    },
    Block {
        hex: "8286 84be 5808 6e6f 2d63 6163 6865",
        fields: REQUEST_2,
        table: TABLE_2,
        size: 110,
    },
    Block {
        hex: "8287 85bf 400a 6375 7374 6f6d 2d6b 6579 0c63 7573 746f 6d2d 7661 6c75 65",
        fields: REQUEST_3,
        table: TABLE_3,
        size: 164,
    },
];

const C4: &[Block<'_>] = &[
    Block {
        hex: "8286 8441 8cf1 e3c2 e5f2 3a6b a0ab 90f4 ff",
        fields: REQUEST_1,
        table: TABLE_1,
        size: 57,
    },
    Block {
        hex: "8286 84be 5886 a8eb 1064 9cbf",
        fields: REQUEST_2,
        table: TABLE_2,
        size: 110,
    },
    Block {
        hex: "8287 85bf 4088 25a8 49e9 5ba9 7d7f 8925 a849 e95b b8e8 b4bf",
        fields: REQUEST_3,
        table: TABLE_3,
        size: 164,
    },
];

const DATE_1: &str = "Mon, 21 Oct 2013 20:13:21 GMT";
const DATE_2: &str = "Mon, 21 Oct 2013 20:13:22 GMT";
const LOCATION: &str = "https://www.example.com";
const COOKIE: &str = "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1";

const RESPONSE_1: Lines<'_> = &[
    (":status", "302"),
    ("cache-control", "private"),
    ("date", DATE_1),
    ("location", LOCATION),
];
const RESPONSE_2: Lines<'_> = &[
    (":status", "307"),
    ("cache-control", "private"),
    ("date", DATE_1),
    ("location", LOCATION),
];
const RESPONSE_3: Lines<'_> = &[
    (":status", "200"),
    ("cache-control", "private"),
    ("date", DATE_2),
    ("location", LOCATION),
    ("content-encoding", "gzip"),
    ("set-cookie", COOKIE),
];
const RTABLE_1: Lines<'_> = &[
    ("location", LOCATION),
    ("date", DATE_1),
    ("cache-control", "private"),
    (":status", "302"),
];
const RTABLE_2: Lines<'_> = &[
    (":status", "307"),
    ("location", LOCATION),
    ("date", DATE_1),
    ("cache-control", "private"),
];
const RTABLE_3: Lines<'_> = &[
    ("set-cookie", COOKIE),
    ("content-encoding", "gzip"),
    ("date", DATE_2),
];

const C5: &[Block<'_>] = &[
    Block {
        hex: "4803 3330 3258 0770 7269 7661 7465 611d 4d6f 6e2c 2032 3120 4f63 7420 3230 3133
              2032 303a 3133 3a32 3120 474d 546e 1768 7474 7073 3a2f 2f77 7777 2e65 7861 6d70
              6c65 2e63 6f6d",
        fields: RESPONSE_1,
        table: RTABLE_1,
        size: 222,
    },
    Block {
        hex: "4803 3330 37c1 c0bf",
        fields: RESPONSE_2,
        table: RTABLE_2,
        size: 222,
    },
    Block {
        hex: "88c1 611d 4d6f 6e2c 2032 3120 4f63 7420 3230 3133 2032 303a 3133 3a32 3220 474d
              54c0 5a04 677a 6970 7738 666f 6f3d 4153 444a 4b48 514b 425a 584f 5157 454f 5049
              5541 5851 5745 4f49 553b 206d 6178 2d61 6765 3d33 3630 303b 2076 6572 7369 6f6e
              3d31",
        fields: RESPONSE_3,
        table: RTABLE_3,
        size: 215,
    },
];

const C6: &[Block<'_>] = &[
    Block {
        hex: "4882 6402 5885 aec3 771a 4b61 96d0 7abe 9410 54d4 44a8 2005 9504 0b81 66e0 82a6
              2d1b ff6e 919d 29ad 1718 63c7 8f0b 97c8 e9ae 82ae 43d3",
        fields: RESPONSE_1,
        table: RTABLE_1,
        size: 222,
    },
    Block {
        hex: "4883 640e ffc1 c0bf",
        fields: RESPONSE_2,
        table: RTABLE_2,
        size: 222,
    },
    Block {
        hex: "88c1 6196 d07a be94 1054 d444 a820 0595 040b 8166 e084 a62d 1bff c05a 839b d9ab
              77ad 94e7 821d d7f2 e6c7 b335 dfdf cd5b 3960 d5af 2708 7f36 72c1 ab27 0fb5 291f
              9587 3160 65c0 03ed 4ee5 b106 3d50 07",
        fields: RESPONSE_3,
        table: RTABLE_3,
        size: 215,
    },
];

const SIZE_256: &str = "3fe101";

fn decode_sequence(blocks: &[Block<'_>], prefix: &str) {
    let mut decoder = Decoder::new();
    for (at, block) in blocks.iter().enumerate() {
        let mut bytes = if at == 0 { hex(prefix) } else { Vec::new() };
        bytes.extend(hex(block.hex));
        let mut fields = Fields::new();
        let outcome = decoder
            .decode(&bytes, &mut fields, HEADER_LIST_BYTES_MAX as usize)
            .unwrap();
        assert!(!outcome.oversized);
        assert_eq!(lines(&fields), owned(block.fields), "block {at}");
        assert_eq!(
            table(&decoder),
            owned(block.table),
            "table after block {at}"
        );
        assert_eq!(decoder.table_bytes(), block.size, "size after block {at}");
    }
}

fn encode_sequence(blocks: &[Block<'_>], peer_table_bytes: usize) {
    let mut encoder = Encoder::new();
    encoder.set_peer_table_bytes(peer_table_bytes);
    for (at, block) in blocks.iter().enumerate() {
        let mut out = Vec::new();
        encoder.begin(&mut out);
        if at == 0 && peer_table_bytes != 4096 {
            assert_eq!(out, hex(SIZE_256), "a smaller table is announced first");
            out.clear();
        }
        for (name, value) in block.fields {
            encoder.field(
                name.as_bytes(),
                value.as_bytes(),
                Indexing::Incremental,
                &mut out,
            );
        }
        assert_eq!(out, hex(block.hex), "block {at}");
        assert_eq!(encoder.table_bytes(), block.size, "size after block {at}");
    }
}

#[test]
fn decodes_rfc7541_c2_fields_alone() {
    for block in C2 {
        decode_sequence(std::slice::from_ref(block), "");
    }
}

#[test]
fn decodes_rfc7541_c3_to_c6_in_sequence() {
    decode_sequence(C3, "");
    decode_sequence(C4, "");
    decode_sequence(C5, SIZE_256);
    decode_sequence(C6, SIZE_256);
}

#[test]
fn encodes_rfc7541_c4_and_c6() {
    encode_sequence(C4, 4096);
    encode_sequence(C6, 256);
}

#[test]
fn encodes_never_indexed_and_without_indexing() {
    let mut encoder = Encoder::new();
    let mut out = Vec::new();
    encoder.field(b"password", b"secret", Indexing::Never, &mut out);
    encoder.field(b":path", b"/sample/path", Indexing::Without, &mut out);
    assert_eq!(out[0], 0x10, "a new name, never indexed");
    assert_eq!(encoder.table_bytes(), 0);
    let mut decoder = Decoder::new();
    let mut fields = Fields::new();
    decoder.decode(&out, &mut fields, 4096).unwrap();
    assert_eq!(
        lines(&fields),
        owned(&[("password", "secret"), (":path", "/sample/path")])
    );
}

const BAD_BLOCKS: &[(&str, HpackError)] = &[
    ("80", HpackError::Index),
    ("be", HpackError::Index),
    ("40", HpackError::Truncated),
    ("4005 6162", HpackError::Truncated),
    ("ff ff ff ff ff 01", HpackError::Integer),
    ("3fe21f", HpackError::TableSize),
    ("82 20", HpackError::SizeUpdateAfterField),
    (
        "4081 ff 00",
        HpackError::Huffman(http2::hpack::HuffmanError::Padding),
    ),
    (
        "4084 ffff ffff 00",
        HpackError::Huffman(http2::hpack::HuffmanError::EndOfString),
    ),
    (
        "4082 1fff 00",
        HpackError::Huffman(http2::hpack::HuffmanError::Padding),
    ),
];

#[test]
fn refuses_malformed_blocks() {
    for (text, expected) in BAD_BLOCKS {
        let mut fields = Fields::new();
        let decoded = Decoder::new().decode(&hex(text), &mut fields, 4096);
        assert_eq!(decoded, Err(*expected), "{text}");
    }
}

#[test]
fn keeps_decoding_past_the_list_bound() {
    let mut encoder = Encoder::new();
    let mut block = Vec::new();
    let value = vec![b'v'; 900];
    for index in 0..4 {
        encoder.field(
            format!("x-{index}").as_bytes(),
            &value,
            Indexing::Incremental,
            &mut block,
        );
    }
    let mut decoder = Decoder::new();
    let mut fields = Fields::new();
    let outcome = decoder.decode(&block, &mut fields, 2100).unwrap();
    assert!(outcome.oversized);
    assert_eq!(fields.len(), 2);
    assert_eq!(
        decoder.table_entries(),
        4,
        "the table follows the whole block"
    );
}

#[test]
fn bounds_the_bytes_a_block_copies() {
    let name = vec![b'n'; 4_062];
    let mut block = vec![0x40, 0x7f, 0xdf, 0x1e];
    block.extend_from_slice(&name);
    block.push(0x00);
    let first = block.len();
    block.resize(first + 64 * 1024, 0);
    for pair in block[first..].chunks_mut(2) {
        pair.copy_from_slice(&[0x7e, 0x00]);
    }
    let mut fields = Fields::new();
    let refused = Decoder::new().decode(&block, &mut fields, 64 * 1024);
    assert_eq!(refused, Err(HpackError::Expansion));

    let mut encoder = Encoder::new();
    let mut honest = Vec::new();
    let value = vec![b'v'; 1_000];
    for index in 0..60 {
        encoder.field(
            format!("x-{}", index % 3).as_bytes(),
            &value,
            Indexing::Incremental,
            &mut honest,
        );
    }
    let decoded = Decoder::new()
        .decode(&honest, &mut fields, 64 * 1024)
        .unwrap();
    assert!(!decoded.oversized);
    assert!(decoded.copied_bytes <= copied_bytes_max(honest.len(), 64 * 1024));
}

fn frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let length = u32::try_from(payload.len()).unwrap().to_be_bytes();
    let mut out = vec![length[1], length[2], length[3], kind, flags];
    out.extend_from_slice(&stream.to_be_bytes());
    out.extend_from_slice(payload);
    out
}

const SERVER_SETTINGS: &[u8] = &[0x00, 0x03, 0x00, 0x00, 0x00, 0x64];

fn settled() -> (Connection, Vec<u8>) {
    let mut out = Vec::new();
    let connection = Connection::start(&mut out);
    let (connection, events, _) = feed(connection, &frame(0x4, 0, 0, SERVER_SETTINGS));
    assert_eq!(events, ["settings", "writable"]);
    (connection, out)
}

fn feed(connection: Connection, input: &[u8]) -> (Connection, Vec<String>, Vec<u8>) {
    let mut out = Vec::new();
    let mut events = Vec::new();
    let (connection, used) = connection
        .read(input, &mut out, &mut |event| events.push(describe(&event)))
        .unwrap();
    assert_eq!(used, input.len());
    (connection, events, out)
}

fn fail(connection: Connection, input: &[u8]) -> (Violation, Vec<u8>) {
    let mut out = Vec::new();
    let failed = connection.read(input, &mut out, &mut |_| {}).unwrap_err();
    (failed.violation, out)
}

fn describe(event: &Event<'_>) -> String {
    match event {
        Event::Head {
            stream,
            status,
            fields,
            end,
        } => {
            format!("head {} {status} {:?} {end}", stream.get(), lines(fields))
        }
        Event::Data { stream, data, end } => {
            format!(
                "data {} {} {end}",
                stream.get(),
                String::from_utf8_lossy(data)
            )
        }
        Event::Reset {
            stream,
            code,
            unprocessed,
        } => {
            format!("reset {} {} {unprocessed}", stream.get(), code.0)
        }
        Event::Failed { stream, error } => format!("failed {} {error:?}", stream.get()),
        Event::Away { last_stream, code } => format!("away {last_stream} {}", code.0),
        Event::Settings => "settings".to_owned(),
        Event::Writable => "writable".to_owned(),
        Event::Pong(payload) => format!("pong {payload:?}"),
    }
}

const GET: Request<'_> = Request {
    method: "GET",
    scheme: "https",
    authority: "www.example.com",
    path: "/",
    fields: &[],
};

#[test]
fn starts_with_the_preface_settings_and_window() {
    let mut out = Vec::new();
    let connection = Connection::start(&mut out);
    let mut expected = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".to_vec();
    expected.extend(hex(
        "000012 04 00 00000000 0002 00000000 0004 00020000 0006 00010000",
    ));
    expected.extend(hex("000004 08 00 00000000 003f0001"));
    assert_eq!(out, expected);
    assert!(!connection.is_settled());
}

#[test]
fn reads_a_response_in_the_first_flight() {
    let mut out = Vec::new();
    let mut connection = Connection::start(&mut out);
    out.clear();
    let Ok(Opened::Sent(stream)) = connection.open(&GET, false, &mut out) else {
        panic!("a GET opens");
    };
    assert_eq!(stream.get(), 1);
    let mut expected = hex("000014 01 05 00000001 82 87 41 8cf1e3c2e5f23a6ba0ab90f4ff 84");
    expected[2] = u8::try_from(expected.len() - 9).unwrap();
    assert_eq!(out, expected);
    let mut input = frame(0x4, 0, 0, &[]);
    input.extend(frame(0x1, 0x4, 1, &hex("88 5c01 35")));
    input.extend(frame(0x0, 0x1, 1, b"hello"));
    let (connection, events, out) = feed(connection, &input);
    assert_eq!(
        events,
        [
            "settings",
            "writable",
            "head 1 200 [(\"content-length\", \"5\")] false",
            "data 1 hello true"
        ]
    );
    assert_eq!(out, frame(0x4, 0x1, 0, &[]));
    assert_eq!(connection.active_streams(), 0);
}

#[test]
fn sends_a_body_within_the_peer_window() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let post = Request {
        method: "POST",
        ..GET
    };
    let Ok(Opened::Sending(body)) = connection.open(&post, true, &mut out) else {
        panic!("a POST opens");
    };
    out.clear();
    let data = vec![b'x'; 70_000];
    let BodySent::More { body, taken } = connection.send_body(body, &data, true, &mut out) else {
        panic!("the window holds part of the body");
    };
    assert_eq!(taken, 65_535);
    assert_eq!(out.len(), 65_535 + 4 * 9);
    let (mut connection, events, _) = feed(connection, &frame(0x8, 0, 0, &hex("00010000")));
    assert_eq!(events, ["writable"]);
    let (connection_after, events, _) = feed(connection, &frame(0x8, 0, 1, &hex("00010000")));
    assert_eq!(events, ["writable"]);
    connection = connection_after;
    out.clear();
    let sent = connection.send_body(body, &data[taken..], true, &mut out);
    assert_eq!(
        sent,
        BodySent::Done {
            stream: sent_stream(&sent),
            taken: 70_000 - 65_535
        }
    );
    assert_eq!(out[4], 0x1, "the last frame ends the stream");
}

fn sent_stream(sent: &BodySent) -> http2::StreamId {
    match sent {
        BodySent::Done { stream, .. } | BodySent::Gone(stream) => *stream,
        BodySent::More { body, .. } => panic!("still sending {body:?}"),
    }
}

#[test]
fn joins_continuations_and_strips_padding() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let _ = connection.open(&GET, false, &mut out).unwrap();
    let mut input = frame(0x1, 0x8 | 0x20, 1, &hex("02 8000000010 88 0000"));
    input.extend(frame(0x9, 0, 1, &hex("5c")));
    input.extend(frame(0x9, 0x4, 1, &hex("0132")));
    input.extend(frame(0x0, 0x8 | 0x1, 1, &hex("03 6f6b 000000")));
    let (connection, events, out) = feed(connection, &input);
    assert_eq!(
        events,
        [
            "head 1 200 [(\"content-length\", \"2\")] false",
            "data 1 ok true"
        ]
    );
    assert_eq!(out, Vec::<u8>::new());
    assert_eq!(connection.active_streams(), 0);
}

#[test]
fn skips_interim_heads_and_reads_trailers() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let _ = connection.open(&GET, false, &mut out).unwrap();
    let mut input = frame(0x1, 0x4, 1, &hex("08 03 313033"));
    input.extend(frame(0x1, 0x4, 1, &hex("88")));
    input.extend(frame(0x0, 0, 1, b"ab"));
    input.extend(frame(0x1, 0x5, 1, &hex("40 0178 0179")));
    let (_, events, _) = feed(connection, &input);
    assert_eq!(
        events,
        ["head 1 200 [] false", "data 1 ab false", "data 1  true"]
    );
}

#[test]
fn resets_malformed_responses() {
    let cases: &[(&str, &str)] = &[
        ("no status", "5c0135"),
        ("two statuses", "88 89"),
        ("status after a field", "5c0135 88"),
        ("request pseudo-field", "88 82"),
        ("uppercase name", "88 40 0141 0162"),
        (
            "connection field",
            "88 40 0a636f6e6e656374696f6e 05636c6f7365",
        ),
        ("value with a newline", "88 40 0178 02610a"),
        ("value with an edge space", "88 40 0178 026120"),
        ("status 101", "08 03 313031"),
        ("status text", "08 03 32300a"),
        ("te other than trailers", "88 40 027465 04677a6970"),
    ];
    for (name, block) in cases {
        let (mut connection, _) = settled();
        let mut out = Vec::new();
        let _ = connection.open(&GET, false, &mut out).unwrap();
        let (connection, events, out) = feed(connection, &frame(0x1, 0x4, 1, &hex(block)));
        assert_eq!(events, ["failed 1 Malformed"], "{name}");
        assert_eq!(out, frame(0x3, 0, 1, &hex("00000001")), "{name}");
        assert_eq!(connection.active_streams(), 0, "{name}");
    }
}

#[test]
fn checks_content_length_against_the_data() {
    for (block, data, expected) in [
        ("88 5c0133", "abcd", "failed 1 Malformed"),
        ("88 5c0133", "ab", "failed 1 Malformed"),
        ("88 5c0132 5c0133", "ab", "failed 1 Malformed"),
    ] {
        let (mut connection, _) = settled();
        let mut out = Vec::new();
        let _ = connection.open(&GET, false, &mut out).unwrap();
        let mut input = frame(0x1, 0x4, 1, &hex(block));
        input.extend(frame(0x0, 0x1, 1, data.as_bytes()));
        let (_, events, _) = feed(connection, &input);
        assert_eq!(
            events.last().map(String::as_str),
            Some(expected),
            "{block} {data}"
        );
    }
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let head = Request {
        method: "HEAD",
        ..GET
    };
    let _ = connection.open(&head, false, &mut out).unwrap();
    let (_, events, _) = feed(connection, &frame(0x1, 0x5, 1, &hex("88 5c0139")));
    assert_eq!(events, ["head 1 200 [(\"content-length\", \"9\")] true"]);
    for block in ["88 5c0133", "88"] {
        let (mut connection, _) = settled();
        let _ = connection.open(&head, false, &mut out).unwrap();
        let mut input = frame(0x1, 0x4, 1, &hex(block));
        input.extend(frame(0x0, 0x1, 1, b"abc"));
        let (_, events, _) = feed(connection, &input);
        assert_eq!(
            events.last().map(String::as_str),
            Some("failed 1 Malformed"),
            "a body after HEAD with {block}"
        );
    }
}

#[test]
fn reports_refused_and_goaway_streams_as_unprocessed() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    for _ in 0..3 {
        let _ = connection.open(&GET, false, &mut out).unwrap();
    }
    let mut input = frame(0x3, 0, 3, &hex("00000007"));
    input.extend(frame(0x7, 0, 0, &hex("00000001 00000000 6279")));
    let (mut connection, events, _) = feed(connection, &input);
    assert_eq!(events, ["reset 3 7 true", "reset 5 0 true", "away 1 0"]);
    assert_eq!(
        connection.open(&GET, false, &mut out).unwrap_err(),
        OpenError::GoingAway
    );
    assert_eq!(connection.active_streams(), 1);
}

#[test]
fn answers_pings() {
    let (connection, _) = settled();
    let (mut connection, events, out) = feed(connection, &frame(0x6, 0, 0, b"12345678"));
    assert_eq!(events, Vec::<String>::new());
    assert_eq!(out, frame(0x6, 0x1, 0, b"12345678"));
    let mut out = Vec::new();
    assert!(connection.ping(*b"abcdefgh", &mut out));
    let (_, events, _) = feed(connection, &frame(0x6, 0x1, 0, b"abcdefgh"));
    assert_eq!(events, ["pong [97, 98, 99, 100, 101, 102, 103, 104]"]);
}

#[test]
fn adopts_peer_settings() {
    let (connection, _) = settled();
    let settings = hex("0003 00000001 0005 00008000 0001 00000000 0006 000000c8");
    let (mut connection, _, _) = feed(connection, &frame(0x4, 0, 0, &settings));
    let mut out = Vec::new();
    let Ok(Opened::Sent(stream)) = connection.open(&GET, false, &mut out) else {
        panic!("a GET opens");
    };
    assert_eq!(out[9], 0x20, "a smaller peer table is announced");
    let busy = connection.open(&GET, false, &mut out);
    assert_eq!(busy.unwrap_err(), OpenError::Busy);
    connection.cancel(stream, &mut out);
    let long = Request {
        path: "/a-path-long-enough-to-pass-the-peer-list-limit",
        ..GET
    };
    let refused = connection.open(&long, false, &mut out);
    assert_eq!(
        refused.unwrap_err(),
        OpenError::Request(RequestError::TooLarge)
    );
}

#[test]
fn credits_the_connection_as_data_arrives() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let mut streams = Vec::new();
    let mut input = Vec::new();
    for index in 0..16_u32 {
        let Ok(Opened::Sent(stream)) = connection.open(&GET, false, &mut out) else {
            panic!("a GET opens");
        };
        streams.push(stream);
        input.extend(frame(0x1, 0x4, 2 * index + 1, &hex("88")));
        input.extend(frame(0x0, 0, 2 * index + 1, &vec![0; 16_384]).repeat(8));
    }
    let (mut connection, _, out) = feed(connection, &input);
    assert_eq!(
        out,
        frame(0x8, 0, 0, &(128_u32 * 16_384).to_be_bytes()),
        "the connection window returns past half, unread"
    );
    let mut out = Vec::new();
    for stream in &streams[..3] {
        connection.cancel(*stream, &mut out);
    }
    out.clear();
    for stream in &streams[..3] {
        connection.consumed(*stream, 8 * 16_384, &mut out);
    }
    assert_eq!(out, Vec::<u8>::new(), "a canceled stream takes no window");
    connection.consumed(streams[3], 8 * 16_384, &mut out);
    assert_eq!(out, frame(0x8, 0, 7, &(16_u32 * 16_384).to_be_bytes()));
}

#[test]
fn refuses_requests_it_must_not_send() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    for (request, expected) in REFUSED_REQUESTS {
        let refused = connection.open(request, false, &mut out);
        assert_eq!(refused.unwrap_err(), OpenError::Request(*expected));
    }
    assert_eq!(out, Vec::<u8>::new(), "a refused request writes nothing");
    let te = Request {
        fields: &[("TE", b"trailers"), ("Accept", b"*/*")],
        ..GET
    };
    assert!(connection.open(&te, false, &mut out).is_ok());
}

const REFUSED_REQUESTS: &[(Request<'_>, RequestError)] = &[
    (
        Request {
            method: "G T",
            ..GET
        },
        RequestError::Method,
    ),
    (
        Request {
            scheme: "ftp",
            ..GET
        },
        RequestError::Scheme,
    ),
    (
        Request {
            authority: "",
            ..GET
        },
        RequestError::Authority,
    ),
    (
        Request {
            path: "/a b",
            ..GET
        },
        RequestError::Path,
    ),
    (
        Request {
            fields: &[("a b", b"x")],
            ..GET
        },
        RequestError::FieldName,
    ),
    (
        Request {
            fields: &[("x", b"a\r\nb")],
            ..GET
        },
        RequestError::FieldValue,
    ),
    (
        Request {
            fields: &[("Connection", b"close")],
            ..GET
        },
        RequestError::ConnectionField,
    ),
    (
        Request {
            fields: &[("host", b"a")],
            ..GET
        },
        RequestError::ConnectionField,
    ),
    (
        Request {
            fields: &[("te", b"gzip")],
            ..GET
        },
        RequestError::ConnectionField,
    ),
];

fn goaway(code: ErrorCode) -> Vec<u8> {
    let mut payload = vec![0; 4];
    payload.extend_from_slice(&code.0.to_be_bytes());
    frame(0x7, 0, 0, &payload)
}

#[test]
fn ends_the_connection_on_each_violation() {
    let cases: Vec<(&str, Vec<u8>, Violation)> = vec![
        ("data first", frame(0x0, 0, 1, b"x"), Violation::Preface),
        (
            "frame too large",
            frame(0x0, 0, 1, &vec![0; 16_385]),
            Violation::FrameSize,
        ),
        (
            "settings on a stream",
            frame(0x4, 0, 1, &[]),
            Violation::StreamZero,
        ),
        (
            "settings not in sixes",
            frame(0x4, 0, 0, &[0; 5]),
            Violation::FrameSize,
        ),
        (
            "push enabled",
            frame(0x4, 0, 0, &hex("0002 00000001")),
            Violation::SettingValue,
        ),
        (
            "frame size too small",
            frame(0x4, 0, 0, &hex("0005 00003fff")),
            Violation::SettingValue,
        ),
        (
            "window too large",
            frame(0x4, 0, 0, &hex("0004 80000000")),
            Violation::FlowControl,
        ),
    ];
    for (name, input, expected) in cases {
        let mut out = Vec::new();
        let connection = Connection::start(&mut out);
        let (violation, out) = fail(connection, &input);
        assert_eq!(violation, expected, "{name}");
        assert_eq!(out, goaway(expected.code()), "{name}");
    }
}

#[test]
fn ends_a_settled_connection_on_each_violation() {
    for (name, input, expected) in settled_violations() {
        let (mut connection, _) = settled();
        let mut out = Vec::new();
        let _ = connection.open(&GET, false, &mut out).unwrap();
        let _ = feed_head(&mut connection);
        let (violation, out) = fail(connection, &input);
        assert_eq!(violation, expected, "{name}");
        assert!(out.ends_with(&goaway(expected.code())), "{name}");
    }
}

fn settled_violations() -> Vec<(&'static str, Vec<u8>, Violation)> {
    let block_open = frame(0x1, 0, 1, &hex("88"));
    let mut interleaved = block_open.clone();
    interleaved.extend(frame(0x6, 0, 0, b"12345678"));
    vec![
        (
            "data on stream 0",
            frame(0x0, 0, 0, b"x"),
            Violation::StreamZero,
        ),
        (
            "data on an idle stream",
            frame(0x0, 0, 3, b"x"),
            Violation::IdleStream,
        ),
        (
            "headers on a server stream",
            frame(0x1, 0x4, 2, &hex("88")),
            Violation::IdleStream,
        ),
        (
            "padding past the payload",
            frame(0x0, 0x8, 1, &hex("05 61")),
            Violation::Padding,
        ),
        (
            "push promise",
            frame(0x5, 0x4, 1, &hex("00000002 88")),
            Violation::Push,
        ),
        ("frame inside a block", interleaved, Violation::Continuation),
        (
            "stray continuation",
            frame(0x9, 0x4, 1, &hex("88")),
            Violation::Continuation,
        ),
        (
            "ping of seven",
            frame(0x6, 0, 0, b"1234567"),
            Violation::FrameSize,
        ),
        (
            "zero window increment",
            frame(0x8, 0, 0, &hex("00000000")),
            Violation::WindowIncrement,
        ),
        (
            "window overflow",
            frame(0x8, 0, 0, &hex("7fffffff")),
            Violation::FlowControl,
        ),
        (
            "rst on stream 0",
            frame(0x3, 0, 0, &hex("00000008")),
            Violation::StreamZero,
        ),
        (
            "bad hpack",
            frame(0x1, 0x4, 1, &hex("80")),
            Violation::Compression(HpackError::Index),
        ),
        (
            "data past the stream window and after its reset",
            frame(0x0, 0, 1, &vec![0; 16_384]).repeat(194),
            Violation::IdleFrames,
        ),
    ]
}

fn feed_head(connection: &mut Connection) -> Vec<String> {
    let taken = std::mem::replace(connection, Connection::start(&mut Vec::new()));
    let (fed, events, _) = feed(taken, &frame(0x1, 0x4, 1, &hex("88")));
    *connection = fed;
    events
}

#[test]
fn bounds_floods() {
    let floods: Vec<(&str, Vec<u8>, Violation)> = vec![
        (
            "pings",
            frame(0x6, 0, 0, b"12345678").repeat(33),
            Violation::AnswersUnsent,
        ),
        (
            "settings",
            frame(0x4, 0, 0, &[]).repeat(33),
            Violation::AnswersUnsent,
        ),
        (
            "empty data",
            frame(0x0, 0, 1, &[]).repeat(129),
            Violation::IdleFrames,
        ),
        (
            "priority",
            frame(0x2, 0, 1, &hex("0000000010")).repeat(129),
            Violation::IdleFrames,
        ),
        (
            "unknown frames",
            frame(0xfa, 0, 0, b"x").repeat(129),
            Violation::IdleFrames,
        ),
        (
            "empty continuations",
            {
                let mut input = frame(0x1, 0, 1, &[]);
                input.extend(frame(0x9, 0, 1, &[]).repeat(17));
                input
            },
            Violation::HeaderBlockTooLarge,
        ),
        (
            "huge block",
            {
                let mut input = frame(0x1, 0, 1, &vec![0x82; 16_384]);
                input.extend(frame(0x9, 0, 1, &vec![0x82; 16_384]).repeat(4));
                input
            },
            Violation::HeaderBlockTooLarge,
        ),
    ];
    for (name, input, expected) in floods {
        let (mut connection, _) = settled();
        let mut out = Vec::new();
        let _ = connection.open(&GET, false, &mut out).unwrap();
        let _ = feed_head(&mut connection);
        let (violation, _) = fail(connection, &input);
        assert_eq!(violation, expected, "{name}");
    }
}

#[test]
fn returns_window_as_data_is_consumed() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let Ok(Opened::Sent(stream)) = connection.open(&GET, false, &mut out) else {
        panic!("a GET opens");
    };
    let _ = feed_head(&mut connection);
    let rounds: [(u32, u32); 4] = [(8, 16), (16, 32), (32, 64), (64, 64)];
    for (frames, returned) in rounds {
        let input = frame(0x0, 0, 1, &vec![b'd'; 16_384]).repeat(frames as usize);
        let (mut fed, events, _) = feed(connection, &input);
        assert_eq!(events.len(), frames as usize, "a full window reads");
        let mut out = Vec::new();
        fed.consumed(stream, (frames * 16_384) as usize, &mut out);
        let expected = frame(0x8, 0, 1, &(returned * 16_384).to_be_bytes());
        assert_eq!(out, expected, "the window doubles to 1 MiB as it is read");
        connection = fed;
    }
    let mut out = Vec::new();
    connection.cancel(stream, &mut out);
    assert_eq!(out, frame(0x3, 0, 1, &hex("00000008")));
}

#[test]
fn stream_errors_name_their_codes() {
    assert_eq!(StreamError::Malformed.code(), ErrorCode::PROTOCOL_ERROR);
    assert_eq!(
        StreamError::FlowControl.code(),
        ErrorCode::FLOW_CONTROL_ERROR
    );
    assert_eq!(StreamError::Closed.code(), ErrorCode::STREAM_CLOSED);
}

#[test]
fn keeps_reading_past_unread_streams() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let mut input = Vec::new();
    for index in 0..5_u32 {
        let _ = connection.open(&GET, false, &mut out).unwrap();
        input.extend(frame(0x1, 0x4, 2 * index + 1, &hex("88")));
    }
    for index in 0..4_u32 {
        input.extend(frame(0x0, 0, 2 * index + 1, &vec![0; 16_384]).repeat(8));
    }
    input.extend(frame(0x0, 0x1, 9, b"x"));
    let (connection, events, _) = feed(connection, &input);
    assert_eq!(
        events.len(),
        5 + 4 * 8 + 1,
        "four unread streams leave room"
    );
    assert_eq!(events.last().map(String::as_str), Some("data 9 x true"));
    let (connection, events, _) = feed(connection, &frame(0x0, 0, 1, b"y"));
    assert_eq!(
        events,
        ["failed 1 FlowControl"],
        "a full stream window ends its stream"
    );
    assert_eq!(connection.active_streams(), 3);
}

fn priorities(count: usize) -> Vec<u8> {
    frame(0x2, 0, 1, &hex("0000000010")).repeat(count)
}

#[test]
fn counts_only_frames_that_change_a_stream() {
    let mut out = Vec::new();
    let (mut connection, _) = settled();
    let _ = connection.open(&GET, false, &mut out).unwrap();
    let _ = feed_head(&mut connection);
    let mut input = Vec::new();
    for _ in 0..3 {
        input.extend(priorities(127));
        input.extend(frame(0x7, 0, 0, &hex("00000001 00000000")));
    }
    assert_eq!(
        fail(connection, &input).0,
        Violation::IdleFrames,
        "repeated GOAWAY"
    );

    let (mut connection, _) = settled();
    let Ok(Opened::Sent(stream)) = connection.open(&GET, false, &mut out) else {
        panic!("a GET opens");
    };
    connection.cancel(stream, &mut out);
    let mut split = frame(0x1, 0, 1, &[]);
    split.extend(frame(0x9, 0x4, 1, &[]));
    assert_eq!(
        fail(connection, &split.repeat(65)).0,
        Violation::IdleFrames,
        "split heads on a closed stream"
    );

    let (mut connection, _) = settled();
    let post = Request {
        method: "POST",
        ..GET
    };
    let Ok(Opened::Sending(body)) = connection.open(&post, true, &mut out) else {
        panic!("a POST opens");
    };
    let BodySent::More { .. } = connection.send_body(body, b"x", false, &mut out) else {
        panic!("a body without its end stays open");
    };
    let mut ones = frame(0x8, 0, 1, &hex("00000001"));
    ones.extend(frame(0x8, 0, 0, &hex("00000001")));
    assert_eq!(
        fail(connection, &ones.repeat(66)).0,
        Violation::IdleFrames,
        "window updates of one"
    );
}

#[test]
fn keeps_no_large_spare_after_trailers() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let _ = connection.open(&GET, false, &mut out).unwrap();
    let mut block = Vec::new();
    Encoder::new().field(b"x-big", &vec![b'v'; 12_000], Indexing::Without, &mut block);
    let mut input = frame(0x1, 0x4, 1, &hex("88"));
    input.extend(frame(0x1, 0x5, 1, &block));
    let (connection, events, _) = feed(connection, &input);
    assert_eq!(events.len(), 2, "{events:?}");
    assert!(
        connection.spare_bytes() <= SPARE_FIELDS_BYTES_MAX,
        "{} spare bytes",
        connection.spare_bytes()
    );
}

const POST: Request<'_> = Request {
    method: "POST",
    ..GET
};

fn sending(connection: &mut Connection) -> http2::RequestBody {
    let mut out = Vec::new();
    let Ok(Opened::Sending(body)) = connection.open(&POST, true, &mut out) else {
        panic!("a POST opens");
    };
    body
}

fn frame_kinds(out: &[u8]) -> Vec<(u8, u8, u32, usize)> {
    let mut kinds = Vec::new();
    let mut at = 0;
    while at + 9 <= out.len() {
        let length =
            usize::from(out[at]) << 16 | usize::from(out[at + 1]) << 8 | usize::from(out[at + 2]);
        let stream = u32::from_be_bytes([out[at + 5], out[at + 6], out[at + 7], out[at + 8]]);
        kinds.push((out[at + 3], out[at + 4], stream, length));
        at += 9 + length;
    }
    kinds
}

#[test]
fn takes_window_returned_in_small_pieces() {
    let (connection, _) = settled();
    let mut input = frame(0x4, 0, 0, &hex("0004 00100000"));
    input.extend(frame(0x8, 0, 0, &hex("000f0000")));
    let (mut connection, _, _) = feed(connection, &input);
    let body = sending(&mut connection);
    let data = vec![b'u'; 600 * 1024];
    let mut out = Vec::new();
    let sent = connection.send_body(body, &data, true, &mut out);
    assert!(matches!(sent, BodySent::Done { .. }), "the upload fits");
    let mut returned = Vec::new();
    for _ in 0..150 {
        returned.extend(frame(0x8, 0, 1, &4_096_u32.to_be_bytes()));
        returned.extend(frame(0x8, 0, 0, &4_096_u32.to_be_bytes()));
    }
    let (connection, _, _) = feed(connection, &returned);
    let flood = frame(0x8, 0, 0, &1_u32.to_be_bytes()).repeat(129);
    let (violation, _) = fail(connection, &flood);
    assert_eq!(
        violation,
        Violation::IdleFrames,
        "window nobody used is idle"
    );
}

#[test]
fn answers_a_server_that_pings_each_second() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let _ = connection.open(&GET, false, &mut out).unwrap();
    let _ = feed_head(&mut connection);
    let ping = frame(0x6, 0, 0, &[7; 8]);
    for second in 0..300_u64 {
        connection.advance(second * 1_000);
        let (mut fed, _, _) = feed(connection, &ping);
        fed.flushed();
        connection = fed;
    }
    let stray_pong = frame(0x6, 0x1, 0, &[9; 8]);
    let (violation, _) = fail(connection, &stray_pong.repeat(129));
    assert_eq!(violation, Violation::IdleFrames, "a ping flood still fails");
}

#[test]
fn reads_data_in_flight_after_a_cancel() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let mut streams = Vec::new();
    let mut heads = Vec::new();
    for index in 0..3_u32 {
        streams.push(connection.open(&GET, false, &mut out).unwrap());
        heads.extend(frame(0x1, 0x4, 2 * index + 1, &hex("88")));
    }
    let (mut connection, _, _) = feed(connection, &heads);
    for opened in streams {
        let Opened::Sent(stream) = opened else {
            panic!("a GET has no body");
        };
        connection.cancel(stream, &mut out);
    }
    let mut late = Vec::new();
    for index in 0..3_u32 {
        late.extend(frame(0x0, 0, 2 * index + 1, &vec![0; 1_024]).repeat(128));
    }
    let (connection, events, _) = feed(connection, &late);
    assert!(events.is_empty(), "late data goes nowhere");
    let (violation, _) = fail(connection, &frame(0x0, 0, 1, b"z").repeat(129));
    assert_eq!(
        violation,
        Violation::IdleFrames,
        "data past the window is idle"
    );
}

#[test]
fn moves_open_streams_with_the_initial_window() {
    let (mut connection, _) = settled();
    let body = sending(&mut connection);
    let mut out = Vec::new();
    let BodySent::More { body, taken } =
        connection.send_body(body, &[b'x'; 1_000], false, &mut out)
    else {
        panic!("the body goes on");
    };
    assert_eq!(taken, 1_000);
    let steps: [(&str, usize); 3] = [
        ("0004 00000fa0", 3_000),
        ("0004 000001f4", 0),
        ("0004 00010000", 64_535),
    ];
    for (setting, capacity) in steps {
        let (fed, _, _) = feed(connection, &frame(0x4, 0, 0, &hex(setting)));
        assert_eq!(fed.send_capacity(&body), capacity, "{setting}");
        connection = fed;
    }
}

#[test]
fn splits_a_large_request_head() {
    let (mut connection, _) = settled();
    let value = vec![b'{'; 20_000];
    let fields: [(&str, &[u8]); 1] = [("x-large", &value)];
    let request = Request {
        fields: &fields,
        ..GET
    };
    let mut out = Vec::new();
    let _ = connection.open(&request, false, &mut out).unwrap();
    let kinds = frame_kinds(&out);
    assert_eq!(kinds.len(), 2);
    assert_eq!(
        kinds[0],
        (0x1, 0x1, 1, 16_384),
        "HEADERS ends the stream only"
    );
    assert_eq!((kinds[1].0, kinds[1].1, kinds[1].2), (0x9, 0x4, 1));
    let mut decoder = Decoder::new();
    let mut block = out[9..9 + 16_384].to_vec();
    block.extend_from_slice(&out[9 + 16_384 + 9..]);
    let mut read = Fields::new();
    let _ = decoder.decode(&block, &mut read, 64 * 1024).unwrap();
    assert_eq!(read.get(4).map(|(_, value)| value.len()), Some(20_000));
}

#[test]
fn resets_a_stream_on_a_bad_window_update() {
    let (mut connection, _) = settled();
    let _ = sending(&mut connection);
    let _ = sending(&mut connection);
    let mut input = frame(0x8, 0, 1, &hex("00000000"));
    input.extend(frame(0x8, 0, 3, &hex("7fffffff")));
    let (connection, events, out) = feed(connection, &input);
    assert_eq!(events, ["failed 1 WindowIncrement", "failed 3 FlowControl"]);
    let mut expected = frame(0x3, 0, 1, &hex("00000001"));
    expected.extend(frame(0x3, 0, 3, &hex("00000003")));
    assert_eq!(out, expected);
    assert_eq!(connection.active_streams(), 0);
}

#[test]
fn returns_padding_without_growing_the_window() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let _ = connection.open(&GET, false, &mut out).unwrap();
    let _ = feed_head(&mut connection);
    let mut payload = vec![254_u8, b'd'];
    payload.extend_from_slice(&[0; 254]);
    let padded = frame(0x0, 0x8, 1, &payload).repeat(1_024);
    let (connection, _, out) = feed(connection, &padded);
    let returned: u32 = frame_kinds(&out)
        .iter()
        .scan(0, |at, &(kind, _, stream, length)| {
            let start = *at + 9;
            *at = start + length;
            Some((kind, stream, start))
        })
        .filter(|&(kind, stream, _)| kind == 0x8 && stream == 1)
        .map(|(_, _, start)| u32::from_be_bytes(out[start..start + 4].try_into().unwrap()))
        .sum();
    assert!(returned > 0, "padding comes back");
    assert!(
        returned <= 1_024 * 255,
        "padding never grows an unread window"
    );
    let (_, events, _) = feed(connection, &frame(0x0, 0, 1, &vec![0; 16_384]).repeat(9));
    assert_eq!(
        events.last().map(String::as_str),
        Some("failed 1 FlowControl"),
        "the window stays at 128 KiB of data"
    );
}

#[test]
fn charges_a_minimum_for_cheap_progress() {
    let (mut connection, _) = settled();
    let mut out = Vec::new();
    let Opened::Sent(stream) = connection.open(&GET, false, &mut out).unwrap() else {
        panic!("a GET has no body");
    };
    let _ = feed_head(&mut connection);
    connection.cancel(stream, &mut out);
    let late = frame(0x0, 0, 1, b"z").repeat(128 + 129);
    let (violation, _) = fail(connection, &late);
    assert_eq!(
        violation,
        Violation::IdleFrames,
        "a 1-byte frame costs 1 KiB of window"
    );

    let (connection, _) = settled();
    let mut input = frame(0x4, 0, 0, &hex("0004 00100000"));
    input.extend(frame(0x8, 0, 0, &hex("000f0000")));
    let (mut connection, _, _) = feed(connection, &input);
    let body = sending(&mut connection);
    let sent = connection.send_body(body, &vec![b'u'; 600 * 1024], true, &mut out);
    assert!(matches!(sent, BodySent::Done { .. }), "the upload fits");
    let ones = frame(0x8, 0, 0, &1_u32.to_be_bytes()).repeat(600 + 129);
    let (violation, _) = fail(connection, &ones);
    assert_eq!(
        violation,
        Violation::IdleFrames,
        "a 1-byte update costs 1 KiB"
    );
}
