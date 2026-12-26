use crate::generate::Rng;

const MAGIC: [u8; 4] = [0x28, 0xb5, 0x2f, 0xfd];
const LONGEST: u32 = 11;
const DIRECT_MAX: usize = 128;
const SINGLE_MAX: usize = 600;

pub fn huffman_frame(rng: &mut Rng) -> Vec<u8> {
    let depths = tree(rng);
    let symbols = alphabet(rng, depths.len());
    let mut weights = weights(&depths, &symbols);
    if rng.below(4) == 0 {
        let at = rng.below(weights.len());
        weights[at] = u8::try_from(rng.below(13)).expect("below 13");
    }
    let codes = codes(&weights);
    let four = rng.below(2) == 0;
    let len = match rng.below(4) {
        0 => rng.below(12),
        1 => rng.below(64),
        _ => rng.below(2000),
    };
    let len = if four { len } else { len.min(SINGLE_MAX) };
    let literals: Vec<u8> = (0..len)
        .map(|_| symbols[rng.below(symbols.len())])
        .collect();
    let mut body = description(&weights);
    if four {
        body.extend(four_streams(&literals, &codes));
    } else {
        body.extend(stream(&literals, &codes));
    }
    frame(&literals, &body, four)
}

fn tree(rng: &mut Rng) -> Vec<u32> {
    let mut depths = vec![1, 1];
    for _ in 0..rng.below(40) {
        let at = rng.below(depths.len());
        if depths[at] < LONGEST {
            depths[at] += 1;
            depths.push(depths[at]);
        }
    }
    depths
}

fn alphabet(rng: &mut Rng, leaves: usize) -> Vec<u8> {
    let mut all: Vec<u8> = (0..=u8::try_from(DIRECT_MAX).expect("128")).collect();
    for at in 0..all.len() {
        let other = at + rng.below(all.len() - at);
        all.swap(at, other);
    }
    let mut symbols = all[..leaves].to_vec();
    symbols.sort_unstable();
    symbols
}

fn weights(depths: &[u32], symbols: &[u8]) -> Vec<u8> {
    let deepest = depths.iter().copied().max().unwrap_or(1);
    let last = usize::from(*symbols.last().expect("a symbol"));
    let mut weights = vec![0u8; last + 1];
    for (&symbol, &depth) in symbols.iter().zip(depths) {
        weights[usize::from(symbol)] = u8::try_from(deepest + 1 - depth).expect("at most 12");
    }
    weights
}

pub fn coded_weights_frame(rng: &mut Rng) -> Vec<u8> {
    let log = 5 + u32::try_from(rng.below(2)).expect("below 2");
    let mut counts = vec![1i16; 2 + rng.below(4)];
    for _ in counts.len()..1 << log {
        let at = rng.below(counts.len());
        counts[at] += 1;
    }
    if rng.below(4) == 0
        && let Some(count) = counts.iter_mut().find(|count| **count == 1)
    {
        *count = -1;
    }
    let most = if rng.below(4) == 0 { 24 } else { 6 };
    let weights = marked(rng, most);
    let literals = vec![0; 1 + rng.below(6)];
    let body = [coded_description(log, &counts, &weights), marked(rng, 3)].concat();
    frame(&literals, &body, false)
}

fn marked(rng: &mut Rng, most: usize) -> Vec<u8> {
    let mut bytes: Vec<u8> = (0..=rng.below(most))
        .map(|_| rng.next_u64().to_le_bytes()[0])
        .collect();
    if let Some(last) = bytes.last_mut().filter(|last| **last == 0) {
        *last = 1;
    }
    bytes
}

fn coded_description(log: u32, counts: &[i16], stream: &[u8]) -> Vec<u8> {
    let distribution = distribution(log, counts);
    let size = u8::try_from(distribution.len() + stream.len()).expect("below 128");
    assert!(size < 128, "a coded description of {size} bytes");
    [&[size][..], &distribution, stream].concat()
}

fn distribution(log: u32, counts: &[i16]) -> Vec<u8> {
    let (mut word, mut held, mut out) = (u64::from(log - 5), 4u32, Vec::new());
    let mut push = |word: &mut u64, held: &mut u32, value: u64, bits: u32| {
        *word |= value << *held;
        *held += bits;
        while *held >= 8 {
            out.push(word.to_le_bytes()[0]);
            *word >>= 8;
            *held -= 8;
        }
    };
    let mut left = (1i32 << log) + 1;
    let mut threshold = 1i32 << log;
    let mut bits = log + 1;
    let mut at = 0;
    while let Some(&count) = counts.get(at) {
        let most = 2 * threshold - 1 - left;
        left -= i32::from(count.unsigned_abs());
        let mut value = i32::from(count) + 1;
        if value >= threshold {
            value += most;
        }
        let width = bits - u32::from(value < most);
        push(
            &mut word,
            &mut held,
            u64::try_from(value).expect("not negative"),
            width,
        );
        // Bound: each round halves `threshold`, from `1 << log`.
        while left < threshold {
            bits -= 1;
            threshold >>= 1;
        }
        at += 1;
        if count == 0 {
            let mut zeros = counts[at..].iter().take_while(|&&count| count == 0).count();
            at += zeros;
            // Bound: each round takes three of the zeros.
            while zeros >= 3 {
                push(&mut word, &mut held, 3, 2);
                zeros -= 3;
            }
            push(&mut word, &mut held, zeros as u64, 2);
        }
    }
    assert_eq!(left, 1, "counts of {} states", 1 << log);
    if held > 0 {
        out.push(word.to_le_bytes()[0]);
    }
    out
}

fn codes(weights: &[u8]) -> Vec<(u32, u32)> {
    let total: u32 = weights
        .iter()
        .filter(|&&w| w > 0 && w < 32)
        .map(|&w| 1 << (w - 1))
        .sum();
    let log = 32 - total.max(1).leading_zeros() - u32::from(total.is_power_of_two());
    let mut codes = vec![(0, 0); 256];
    let mut code = 0u32;
    let mut length = 0;
    for weight in 1..=12 {
        for (symbol, &w) in weights.iter().enumerate() {
            if u32::from(w) != weight {
                continue;
            }
            let bits = (log + 1).saturating_sub(weight).max(1);
            if length > bits {
                code >>= length - bits;
            }
            length = bits;
            codes[symbol] = (code, bits);
            code += 1;
        }
    }
    codes
}

fn description(weights: &[u8]) -> Vec<u8> {
    let given = &weights[..weights.len() - 1];
    let mut out = vec![u8::try_from(127 + given.len().max(1)).expect("at most 255")];
    let given = if given.is_empty() { &[0][..] } else { given };
    for pair in given.chunks(2) {
        out.push(pair[0] << 4 | pair.get(1).copied().unwrap_or(0) & 0xf);
    }
    out
}

fn stream(literals: &[u8], codes: &[(u32, u32)]) -> Vec<u8> {
    let mut out = Vec::new();
    let (mut word, mut held) = (0u64, 0u32);
    let mut put = |value: u64, bits: u32, out: &mut Vec<u8>| {
        word |= (value & ((1 << bits) - 1)) << held;
        held += bits;
        while held >= 8 {
            out.push(word.to_le_bytes()[0]);
            word >>= 8;
            held -= 8;
        }
    };
    for &literal in literals.iter().rev() {
        let (code, bits) = codes[usize::from(literal)];
        put(u64::from(code), bits, &mut out);
    }
    put(1, 1, &mut out);
    if held > 0 {
        out.push(word.to_le_bytes()[0]);
    }
    out
}

fn four_streams(literals: &[u8], codes: &[(u32, u32)]) -> Vec<u8> {
    let quarter = literals.len().div_ceil(4);
    let streams: Vec<Vec<u8>> = (0..4)
        .map(|k| {
            let from = (k * quarter).min(literals.len());
            let to = ((k + 1) * quarter).min(literals.len());
            stream(&literals[from..to], codes)
        })
        .collect();
    let mut out = Vec::new();
    for stream in &streams[..3] {
        out.extend(
            u16::try_from(stream.len())
                .unwrap_or(u16::MAX)
                .to_le_bytes(),
        );
    }
    for stream in streams {
        out.extend(stream);
    }
    out
}

fn frame(literals: &[u8], body: &[u8], four: bool) -> Vec<u8> {
    let (len, compressed) = (literals.len() as u64, body.len() as u64);
    let header = match (four, len.max(compressed)) {
        (false, ..1024) => (2 | (len << 4) | (compressed << 14), 3),
        (true, ..1024) => (2 | 1 << 2 | (len << 4) | (compressed << 14), 3),
        (_, ..16384) => (2 | 2 << 2 | (len << 4) | (compressed << 18), 4),
        _ => (2 | 3 << 2 | (len << 4) | (compressed << 22), 5),
    };
    let mut block = header.0.to_le_bytes()[..header.1].to_vec();
    block.extend(body);
    block.push(0);
    let mut out = MAGIC.to_vec();
    out.extend([0x80, 0x18]);
    out.extend(u32::try_from(len).unwrap_or(u32::MAX).to_le_bytes());
    let block_header = 1 | 2 << 1 | u32::try_from(block.len()).expect("below 2^21") << 3;
    out.extend(&block_header.to_le_bytes()[..3]);
    out.extend(block);
    out
}

pub fn found() -> [(&'static str, Vec<u8>); 5] {
    let jump = [1, 0, 1, 0, 1, 0];
    let four = |streams: [u8; 4]| [&[129, 0x11][..], &jump, &streams].concat();
    [
        (
            "a block of 5000 bytes in a frame whose window is 1920 bytes",
            vec![
                0x28, 0xb5, 0x2f, 0xfd, 0x04, 0x07, 0x4d, 0x00, 0x00, 0x10, 0x07, 0x07, 0x01, 0x00,
                0x83, 0xd3, 0x03, 0x2c, 0x75, 0x7d, 0x2a, 0x53,
            ],
        ),
        (
            "four streams of four literals",
            frame(&[2; 4], &four([3, 3, 3, 3]), true),
        ),
        (
            "four streams of three literals",
            frame(&[2; 3], &four([3, 3, 3, 1]), true),
        ),
        (
            "a Huffman tree of weights 2, 2 and 3, with no code of the longest length",
            frame(&[2], &[129, 0x22, 3], false),
        ),
        (
            "a weight stream of no bits, too short for its two first states",
            frame(
                &[2],
                &[coded_description(5, &[1, 31], &[1]), vec![3]].concat(),
                false,
            ),
        ),
    ]
}

pub fn reserved_sizes() -> [(&'static str, Vec<u8>, bool); 2] {
    let frame = |size: u64| {
        let mut out = [&MAGIC[..], &[0xe0]].concat();
        out.extend(size.to_le_bytes());
        out.extend([0x19, 0, 0, b'a', b'b', b'c']);
        out
    };
    [
        (
            "a declared content size of 2^64-2",
            frame(u64::MAX - 1),
            false,
        ),
        ("a declared content size of 2^64-1", frame(u64::MAX), true),
    ]
}

pub const UNCHECKED_LEN: usize = 2052;

pub fn unchecked() -> [(&'static str, Vec<u8>); 2] {
    [
        (
            "a match 2000 bytes back under a window of 1 KiB",
            far_match(false),
        ),
        (
            "a match 2000 bytes back, and a checksum of zeros",
            far_match(true),
        ),
    ]
}

fn far_match(checksum: bool) -> Vec<u8> {
    let mut out = MAGIC.to_vec();
    out.extend([if checksum { 4 } else { 0 }, 0]);
    for block in 0..2u32 {
        out.extend([0x00, 0x20, 0x00]);
        out.extend((0..1024u32).map(|i| u8::try_from((i * 7 + block) % 251).expect("below 251")));
    }
    out.extend([0x45, 0x00, 0x00]);
    out.extend([0x00, 0x01, 0x54, 0x00, 0x0a, 0x01, 0xd3, 0x07]);
    if checksum {
        out.extend([0; 4]);
    }
    out
}

fn low_weights() -> Vec<u8> {
    let description = coded_description(5, &[-1; 32], &[1]);
    frame(&[2], &[description, vec![3]].concat(), false)
}

pub fn edges(rng: &mut Rng) -> Vec<(&'static str, Vec<u8>, bool)> {
    let one_bit = [1, 1];
    let literals: Vec<u8> = (0..24)
        .map(|_| u8::try_from(rng.below(2)).expect("0 or 1"))
        .collect();
    let tree = [description(&one_bit), stream(&literals, &codes(&one_bit))].concat();
    let mut edges = vec![(
        "a tree of two direct weights under a header of 128",
        frame(&literals, &tree, false),
        true,
    )];
    edges.extend(short_streams());
    edges.extend([
        (
            "RLE literals as many as a window of 1 KiB",
            rle_window_literals(),
            true,
        ),
        ("a block of 32,612 sequences", many_sequences(), true),
        (
            "a weight table whose 32 states all hold symbols of less than one state",
            low_weights(),
            false,
        ),
        (
            "two blocks of Huffman literals alone",
            literal_blocks(rng),
            true,
        ),
        ("two sequences of 61 bits and of 5", deep_states(0), true),
        (
            "33,000 literals, then two sequences of 76 bits and of 5",
            deep_states(33_000),
            true,
        ),
    ]);
    edges.extend(long_codes(rng));
    edges.extend([
        (
            "4096 literals under the last tree, in streams of no bytes",
            streamless_literals(rng),
            false,
        ),
        (
            "a Huffman tree of 256 weights, one of 12",
            heavy_weights(TOO_MANY_WEIGHTS_BITS),
            false,
        ),
        (
            "a weight distribution with no stream after it",
            bare_distribution(),
            false,
        ),
        (
            "an FSE table description cut short",
            header(0, None, &[(true, 2, vec![0, 1, 2 << 6, 4])]),
            false,
        ),
        (
            "an FSE table description whose zeros reach its last code at the block's end",
            header(
                0,
                None,
                &[(true, 2, vec![0, 1, 2 << 6, 33, 240, 253, 255, 255])],
            ),
            false,
        ),
    ]);
    edges
}

fn long_codes(rng: &mut Rng) -> [(&'static str, Vec<u8>, bool); 3] {
    [
        (
            "codes of 1 and 11 bits in turn, decoded two at a time",
            long_pair_literals(rng),
            true,
        ),
        (
            "codes of 1 to 12 bits, one longer than RFC 8878 allows",
            twelve_bit_literals(rng),
            true,
        ),
        (
            "four streams of 1,000 literals each, without their first bytes",
            past_start_literals(rng),
            true,
        ),
    ]
}

fn short_streams() -> [(&'static str, Vec<u8>, bool); 3] {
    let jump = [1, 0, 1, 0, 1, 0];
    let four = [&[129, 0x11][..], &jump, &[3; 4]].concat();
    [
        (
            "four streams of one byte each for 1000 literals",
            frame(&[2; 1000], &four, true),
            false,
        ),
        (
            "four streams of one byte each for 4096 literals, decoded two at a time",
            frame(&[2; 4096], &four, true),
            false,
        ),
        (
            "one stream of one byte for 600 literals",
            frame(&[2; 600], &[129, 0x11, 3], false),
            false,
        ),
    ]
}

fn header(window: u8, content: Option<usize>, blocks: &[(bool, u8, Vec<u8>)]) -> Vec<u8> {
    let mut out = MAGIC.to_vec();
    match content {
        Some(content) => {
            out.extend([0x80, window]);
            out.extend(u32::try_from(content).expect("below 4 GiB").to_le_bytes());
        }
        None => out.extend([0, window]),
    }
    for (last, kind, body) in blocks {
        let size = u32::try_from(body.len()).expect("below 2^21");
        let block = u32::from(*last) | u32::from(*kind) << 1 | size << 3;
        out.extend(&block.to_le_bytes()[..3]);
        out.extend(body);
    }
    out
}

fn rle_window_literals() -> Vec<u8> {
    let literals = 1024u16;
    let mut body = (1 | 1 << 2 | literals << 4).to_le_bytes().to_vec();
    body.extend([b'q', 0]);
    header(0, Some(usize::from(literals)), &[(true, 2, body)])
}

fn many_sequences() -> Vec<u8> {
    const COUNT: usize = 32_612;
    let mut body = u32::try_from(3 << 2 | COUNT << 4)
        .expect("20 bits")
        .to_le_bytes()[..3]
        .to_vec();
    body.extend((0..COUNT).map(|i| u8::try_from(i * 7 % 251).expect("below 251")));
    body.push(255);
    body.extend(
        u16::try_from(COUNT - 0x7f00)
            .expect("below 2^16")
            .to_le_bytes(),
    );
    body.extend([1 << 6 | 1 << 4 | 1 << 2, 1, 0, 0, 1]);
    header(7 << 3 | 1, Some(4 * COUNT), &[(true, 2, body)])
}

fn skewed_literals(rng: &mut Rng, len: usize) -> (Vec<u8>, Vec<u8>) {
    sampled_literals(
        rng,
        &[2, 2, 2, 4, 4, 4, 6, 6, 6, 8, 8, 8, 9, 10, 11, 11],
        len,
    )
}

fn sampled_literals(rng: &mut Rng, depths: &[u32], len: usize) -> (Vec<u8>, Vec<u8>) {
    let symbols: Vec<u8> = (0..depths.len())
        .map(|at| u8::try_from(at * 7 + 1).expect("below 256"))
        .collect();
    let mut slots = Vec::new();
    for (&symbol, &depth) in symbols.iter().zip(depths) {
        slots.extend(std::iter::repeat_n(symbol, 1 << (LONGEST - depth)));
    }
    assert_eq!(slots.len(), 1 << LONGEST, "the depths form a complete code");
    let literals = (0..len).map(|_| slots[rng.below(slots.len())]).collect();
    (weights(depths, &symbols), literals)
}

fn long_pair_literals(rng: &mut Rng) -> Vec<u8> {
    let (weights, mut literals) =
        sampled_literals(rng, &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11], 8_000);
    for pair in literals.as_chunks_mut::<64>().0 {
        (pair[0], pair[1]) = (1, 11 * 7 + 1);
    }
    let codes = codes(&weights);
    let body = [description(&weights), four_streams(&literals, &codes)].concat();
    frame(&literals, &body, true)
}

fn twelve_bit_literals(rng: &mut Rng) -> Vec<u8> {
    let depths: Vec<u32> = (1..=12).chain([12]).collect();
    let symbols: Vec<u8> = (0..=12).collect();
    let weights = weights(&depths, &symbols);
    let mut literals: Vec<u8> = (0..400)
        .map(|_| symbols[rng.below(symbols.len())])
        .collect();
    literals[..symbols.len()].copy_from_slice(&symbols);
    let body = [description(&weights), stream(&literals, &codes(&weights))].concat();
    frame(&literals, &body, false)
}

fn past_start_literals(rng: &mut Rng) -> Vec<u8> {
    let (weights, literals) = skewed_literals(rng, 4_000);
    let codes = codes(&weights);
    let streams: Vec<Vec<u8>> = literals
        .chunks(1_000)
        .map(|part| stream(part, &codes)[1..].to_vec())
        .collect();
    let mut body = description(&weights);
    for stream in &streams[..3] {
        body.extend(
            u16::try_from(stream.len())
                .expect("below 2^16")
                .to_le_bytes(),
        );
    }
    body.extend(streams.concat());
    frame(&literals, &body, true)
}

fn literal_blocks(rng: &mut Rng) -> Vec<u8> {
    let (weights, first) = skewed_literals(rng, 128 << 10);
    let codes = codes(&weights);
    let (_, second) = skewed_literals(rng, 40_000);
    let section = |kind: u64, literals: &[u8], tree: &[u8]| {
        let streams = [tree, &four_streams(literals, &codes)].concat();
        let (len, compressed) = (literals.len() as u64, streams.len() as u64);
        let mut body = (kind | 3 << 2 | len << 4 | compressed << 22).to_le_bytes()[..5].to_vec();
        body.extend(streams);
        body.push(0);
        body
    };
    let blocks = [
        (false, 2, section(2, &first, &description(&weights))),
        (true, 2, section(3, &second, &[])),
    ];
    header(8 << 3, Some(first.len() + second.len()), &blocks)
}

pub const LONG_OFFSET_LEN: usize = 33 * (128 << 10) + 32;

pub fn long_offset() -> (&'static str, Vec<u8>) {
    let mut blocks: Vec<(bool, u8, Vec<u8>)> = (0..33u32)
        .map(|block| {
            let bytes =
                (0..128u32 << 10).map(|i| u8::try_from((i * 13 + block) % 241).expect("below 241"));
            (false, 0, bytes.collect())
        })
        .collect();
    let mut body = vec![0, 1, 1 << 6 | 1 << 2, 0, 29];
    body.extend(bitstream(&[(18, 5), (5_699, 22)]));
    blocks.push((true, 2, body));
    let frame = header(13 << 3, Some(LONG_OFFSET_LEN), &blocks);
    ("a match 4,200,000 bytes back by offset code 22", frame)
}

pub const LATE_LITERALS_AT: usize = 100_000;

pub fn late_literals(rng: &mut Rng) -> Vec<u8> {
    let (weights, literals) = skewed_literals(rng, 120_000);
    let streams = [
        description(&weights),
        four_streams(&literals, &codes(&weights)),
    ]
    .concat();
    let (len, compressed) = (literals.len() as u64, streams.len() as u64);
    let mut section = (2 | 3 << 2 | len << 4 | compressed << 22).to_le_bytes()[..5].to_vec();
    section.extend(streams);
    section.push(0);
    let raw = (0..LATE_LITERALS_AT).map(|i| u8::try_from(i % 239).expect("below 239"));
    let blocks = [(false, 0, raw.collect()), (true, 2, section)];
    header(8 << 3, None, &blocks)
}

fn deep_states(literals: u16) -> Vec<u8> {
    const BLOCKS: u32 = 5;
    let mut blocks: Vec<(bool, u8, Vec<u8>)> = (0..BLOCKS)
        .map(|block| {
            let bytes = (0..128u32 << 10)
                .map(|i| u8::try_from((i * 31 + block * 7) % 251).expect("below 251"));
            (false, 0, bytes.collect())
        })
        .collect();
    let (code, extra) = match literals {
        0 => (0, (0, 0)),
        _ => (34, (u64::from(literals - (1 << 15)), 15)),
    };
    let mut lengths = vec![0; code.max(1) + 1];
    (lengths[1], lengths[code]) = (511, -1);
    let mut offsets = [0; 20];
    (offsets[4], offsets[5], offsets[19]) = (254, -1, -1);
    let mut matches = [0; 53];
    (matches[0], matches[52]) = (511, -1);
    let fields = [
        (511, 9),
        (254, 8),
        (511, 9),
        (75_715, 19),
        (4_461, 16),
        extra,
        (0, 9),
        (0, 9),
        (255, 8),
        (0, 5),
    ];
    let count = u32::from(literals) + 1;
    let mut body = (3 << 2 | count << 4).to_le_bytes()[..3].to_vec();
    body.extend((0..count).map(|i| u8::try_from(i % 241).expect("below 241")));
    body.extend([2, 2 << 6 | 2 << 4 | 2 << 2]);
    body.extend(distribution(9, &lengths));
    body.extend(distribution(8, &offsets));
    body.extend(distribution(9, &matches));
    body.extend(bitstream(&fields));
    blocks.push((true, 2, body));
    let content = (BLOCKS as usize) * (128 << 10) + usize::from(literals) + 70_000 + 4;
    header(10 << 3, Some(content), &blocks)
}

fn bitstream(fields: &[(u64, u32)]) -> Vec<u8> {
    let mut read = vec![true];
    for &(value, bits) in fields {
        assert_eq!(value >> bits, 0, "a value of {bits} bits");
        read.extend((0..bits).rev().map(|bit| value >> bit & 1 == 1));
    }
    let mut out = vec![0u8; read.len().div_ceil(8)];
    for (at, &bit) in read.iter().rev().enumerate() {
        out[at / 8] |= u8::from(bit) << (at % 8);
    }
    out
}

const TOO_MANY_WEIGHTS_BITS: u32 = 254;

fn heavy_weights(bits: u32) -> Vec<u8> {
    let mut counts = [0; 13];
    (counts[0], counts[12]) = (16, 16);
    let mut fields = vec![(0, 5), (16, 5)];
    fields.extend((0..bits).map(|at| (u64::from(at % 3 == 0), 1)));
    let body = [coded_description(5, &counts, &bitstream(&fields)), vec![1]].concat();
    let sized = frame(&[0; 4], &body, false);
    [&sized[..4], &[0, sized[5]], &sized[10..]].concat()
}

fn streamless_literals(rng: &mut Rng) -> Vec<u8> {
    let (weights, literals) = skewed_literals(rng, 1_000);
    let streams = [
        description(&weights),
        four_streams(&literals, &codes(&weights)),
    ]
    .concat();
    let (len, compressed) = (literals.len() as u64, streams.len() as u64);
    let mut first = (2 | 2 << 2 | len << 4 | compressed << 18).to_le_bytes()[..4].to_vec();
    first.extend(streams);
    first.push(0);
    let mut second = (3 | 2 << 2 | 4_096u32 << 4).to_le_bytes().to_vec();
    second.push(0);
    header(8 << 3, None, &[(false, 2, first), (true, 2, second)])
}

fn bare_distribution() -> Vec<u8> {
    let body = [coded_description(6, &[2, 62], &[]), vec![1]].concat();
    let sized = frame(&[0; 4], &body, false);
    [&sized[..4], &[0, sized[5]], &sized[10..]].concat()
}
