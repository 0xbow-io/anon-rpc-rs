mod canaries;
pub mod craft;
pub mod generate;
mod oracle;
mod walk;

use zstd_decoder::{Decoder, Error, canary, decode, decode_up_to};

pub use oracle::Oracle;

pub const CHECKS: [(&str, u64); 27] = [
    ("accepted", 1),
    ("refused", 1),
    ("longer", 1),
    ("shorter", 1),
    ("window-refused", 1),
    ("trailing-bytes", 1),
    ("history", 1),
    ("too-small", 1),
    ("checksum", 1),
    ("unknown-size", 1),
    ("single-segment", 1),
    ("raw-block", 1),
    ("rle-block", 1),
    ("compressed-block", 1),
    ("raw-literals", 1),
    ("rle-literals", 1),
    ("huffman-literals", 1),
    ("treeless-literals", 1),
    ("four-streams", 1),
    ("no-sequences", 1),
    ("predefined-tables", 1),
    ("rle-tables", 1),
    ("fse-tables", 1),
    ("repeated-tables", 1),
    ("direct-weights", 1),
    ("window-below-128k", 1),
    ("up-to", 1),
];

const ACCEPTED: usize = 0;
const REFUSED: usize = 1;
const LONGER: usize = 2;
const SHORTER: usize = 3;
const WINDOW_REFUSED: usize = 4;
const TRAILING: usize = 5;
const HISTORY: usize = 6;
const TOO_SMALL: usize = 7;
const UP_TO: usize = 26;
const UP_TO_SPARE: usize = 1 << 12;

pub const CANARIES: [&str; 5] = [
    "output-byte-changed",
    "output-byte-dropped",
    "offset-one-back",
    "reserved-bit-ignored",
    "byte-unwritten",
];

pub const ALLOWED: [(&str, &str, u64); 6] = [
    (
        "skippable-frame",
        "libzstd skips a skippable frame and decodes nothing; the decoder reads one zstd frame \
         and refuses any other, as its docs say",
        1,
    ),
    (
        "four-stream-bits-left",
        "libzstd's fast four-stream Huffman path (huf_decompress.c, the `_internal_fast` \
         functions) checks each stream's output length and not that its bits are spent, while \
         its other path and the decoder refuse such a stream (RFC 8878 section 4.2.2); the \
         decoder must decode the frame to libzstd's bytes with that one check relaxed",
        1,
    ),
    (
        "four-stream-past-start",
        "libzstd's fast four-stream path reads a stream's last bits from up to 8 bytes before \
         its start, which belong to the jump table or the stream before; the decoder refuses \
         such a stream (RFC 8878 section 4.2.2) and must decode the frame to as many bytes with \
         that check relaxed",
        1,
    ),
    (
        "huffman-12-bit-codes",
        "libzstd's decoder reads Huffman codes of up to 12 bits (`HUF_TABLELOG_MAX`) and its \
         encoder writes at most 11; the decoder refuses longer than 11, the limit of RFC 8878 \
         section 4.2.1.1, and keeps its tables at 2^11 entries",
        1,
    ),
    (
        "four-stream-no-end-mark",
        "libzstd's fast four-stream path reads a stream whose last byte is zero as if a marker \
         bit followed it, while its other path and the decoder refuse it (RFC 8878 section \
         4.2.2); the decoder must decode the frame to libzstd's bytes reading it so",
        0,
    ),
    (
        "reserved-content-size",
        "libzstd 1.6.0 reads a declared content size of 2^64-1 as unknown \
         (`ZSTD_CONTENTSIZE_UNKNOWN`) and decodes the frame; the zstd format 0.4.8 reserves it \
         and 2^64-2, and the decoder refuses both",
        1,
    ),
];

pub const CAPACITY: usize = 1 << 20;
const BITS_LEFT: &str = "a zstd literal stream has bits left over";
const PAST_START: &str = "a zstd literal stream reads past its start";
const NO_LAST_BIT: &str = "a zstd stream has no last bit";
const LONG_CODES: &str = "a zstd Huffman code is longer than 11 bits";
pub const RESERVED_SIZE: &str = "the zstd frame declares a reserved content size";
pub const WINDOW: u64 = (1 << 31) + 7 * (1 << 28);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub allowed: [u64; ALLOWED.len()],
    pub inputs: u64,
    pub digest: u64,
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

impl Default for Counts {
    fn default() -> Self {
        Self {
            evaluated: [0; CHECKS.len()],
            armed: [0; CANARIES.len()],
            fired: [0; CANARIES.len()],
            allowed: [0; ALLOWED.len()],
            inputs: 0,
            digest: FNV_OFFSET,
        }
    }
}

impl Counts {
    pub(crate) fn evaluate(&mut self, check: usize) {
        self.evaluated[check] += 1;
    }

    fn absorb(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.digest = (self.digest ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    }

    fn absorb_result(&mut self, result: &Decoded<'_>) {
        match result {
            Ok((out, rest)) => {
                self.absorb(&[0]);
                self.absorb(&(out.len() as u64).to_le_bytes());
                self.absorb(out);
                self.absorb(&(rest.len() as u64).to_le_bytes());
            }
            Err(error) => {
                self.absorb(&[1]);
                self.absorb(format!("{error:?}").as_bytes());
            }
        }
    }
}

type Decoded<'f> = Result<(Vec<u8>, &'f [u8]), Error>;

pub(crate) fn same(ours: &Decoded<'_>, bytes: &[u8], rest: &[u8]) -> bool {
    matches!(ours, Ok((out, after)) if out == bytes && *after == rest)
}

pub(crate) fn refused(ours: &Decoded<'_>) -> bool {
    ours.is_err()
}

pub fn comparator_self_test() {
    let bytes = b"zstd frame bytes".to_vec();
    let rest: &[u8] = &[1, 2];
    assert!(
        same(&Ok((bytes.clone(), rest)), &bytes, rest),
        "equal bytes agree"
    );
    let mut changed = bytes.clone();
    changed[3] ^= 1;
    assert!(
        !same(&Ok((changed, rest)), &bytes, rest),
        "a changed byte differs"
    );
    let dropped = bytes[..bytes.len() - 1].to_vec();
    assert!(
        !same(&Ok((dropped, rest)), &bytes, rest),
        "a dropped byte differs"
    );
    assert!(
        !same(&Ok((bytes.clone(), &rest[1..])), &bytes, rest),
        "other bytes after differ"
    );
    let refusal: Decoded<'_> = Err(Error::Invalid("refused"));
    assert!(!same(&refusal, &bytes, rest), "a refusal is not a decode");
    assert!(refused(&refusal), "a refusal is a refusal");
    assert!(!refused(&Ok((bytes, rest))), "a decode is not a refusal");
}

pub fn fill_self_test() {
    let frame = *b"\x28\xb5\x2f\xfd\x20\x03\x19\x00\x00abc";
    for fill in [0, 0xff] {
        canary::set_fill(fill);
        canary::plant(canary::BYTE_UNWRITTEN);
        let ours = decode(&frame, 3, WINDOW);
        canary::plant(canary::NONE);
        canary::set_fill(0);
        assert_eq!(
            ours.map(|(out, _)| out),
            Ok(vec![b'a', b'b', fill]),
            "the fill shows in the byte left unwritten"
        );
    }
}

pub struct Input<'a> {
    pub previous: &'a [u8],
    pub frame: &'a [u8],
}

impl<'a> Input<'a> {
    pub fn read(data: &'a [u8]) -> Self {
        let (split, rest) = data.split_at(data.len().min(2));
        let mut count = [0; 2];
        count[..split.len()].copy_from_slice(split);
        let at = usize::from(u16::from_le_bytes(count)).min(rest.len());
        let (previous, frame) = rest.split_at(at);
        Self { previous, frame }
    }

    pub fn write(previous: &[u8], frame: &[u8]) -> Vec<u8> {
        let count = u16::try_from(previous.len()).unwrap_or(u16::MAX);
        let previous = &previous[..usize::from(count)];
        [&count.to_le_bytes()[..], previous, frame].concat()
    }
}

pub fn check(input: &Input<'_>, oracle: &mut Oracle, counts: &mut Counts) {
    counts.inputs += 1;
    let frame = input.frame;
    match oracle.decode(frame) {
        oracle::Verdict::Decodes { bytes, frame_len } => {
            counts.evaluate(ACCEPTED);
            walk::reach(&frame[..frame_len], counts);
            accepted(input, &bytes, frame_len, counts);
            canaries::run(input, &bytes, frame_len, counts);
        }
        oracle::Verdict::Skippable => {
            let ours = decode(frame, 0, WINDOW);
            assert!(refused(&ours), "the decoder reads a skippable frame");
            counts.allowed[0] += 1;
            counts.absorb_result(&ours);
        }
        oracle::Verdict::Refuses { too_small } => {
            counts.evaluate(REFUSED);
            if too_small {
                counts.evaluate(TOO_SMALL);
            }
            refuses(frame, counts);
            canaries::run_refused(frame, counts);
        }
    }
}

fn accepted(input: &Input<'_>, bytes: &[u8], frame_len: usize, counts: &mut Counts) {
    let frame = input.frame;
    let (len, rest) = (bytes.len(), &frame[frame_len..]);
    canary::set_fill(0);
    let ours = decode(frame, len, WINDOW);
    counts.absorb_result(&ours);
    if let Err(Error::Invalid(message @ (BITS_LEFT | PAST_START | NO_LAST_BIT))) = ours {
        lenient(frame, (bytes, rest), message, counts);
        return;
    }
    if let Err(Error::Invalid(LONG_CODES)) = ours {
        counts.allowed[3] += 1;
        return;
    }
    if let Err(Error::Invalid(RESERVED_SIZE)) = ours {
        counts.allowed[5] += 1;
        return;
    }
    assert!(
        same(&ours, bytes, rest),
        "the decoder's {:?} differs from libzstd's {len} bytes and {} after",
        ours.as_ref().map(|(out, after)| (out.len(), after.len())),
        rest.len()
    );
    if !rest.is_empty() {
        counts.evaluate(TRAILING);
    }
    let mut decoder = Decoder::new();
    if !input.previous.is_empty() {
        counts.evaluate(HISTORY);
        let before = decoder.decode(input.previous, CAPACITY, WINDOW);
        counts.absorb(&[u8::from(before.is_ok())]);
    }
    canary::set_fill(0xff);
    let kept = decoder.decode(frame, len, WINDOW);
    canary::set_fill(0);
    assert!(
        same(&kept, bytes, rest),
        "a kept decoder, or another fill of the output's room, decodes otherwise"
    );
    lengths(frame, len, counts);
    up_to(frame, (bytes, rest), &mut decoder, counts);
    let window = walk::window(frame).unwrap_or(0);
    if window > 0 {
        counts.evaluate(WINDOW_REFUSED);
        let narrow = decode(frame, len, window - 1);
        assert!(
            matches!(narrow, Err(Error::Invalid(_))),
            "a window of {window} bytes decodes under a bound one less"
        );
        let exact = decode(frame, len, window);
        assert!(
            same(&exact, bytes, rest),
            "a window of {window} bytes doesn't decode under a bound of as many"
        );
    }
}

fn lenient(frame: &[u8], (bytes, rest): (&[u8], &[u8]), message: &str, counts: &mut Counts) {
    assert!(
        message != NO_LAST_BIT || walk::unmarked_four_streams(frame),
        "the decoder refuses a stream libzstd decodes for its missing end mark"
    );
    let at = |level| {
        canary::set_lenient(level);
        let ours = decode(frame, bytes.len(), WINDOW);
        canary::set_lenient(canary::STRICT);
        ours
    };
    for (level, allowed) in [
        (canary::BITS_LEFT_ACCEPTED, 1),
        (canary::PAST_START_ACCEPTED, 2),
        (canary::UNMARKED_ACCEPTED, 4),
    ] {
        if same(&at(level), bytes, rest) {
            counts.allowed[allowed] += 1;
            return;
        }
    }
    let past = at(canary::UNMARKED_ACCEPTED);
    assert!(
        matches!(&past, Ok((out, after)) if out.len() == bytes.len() && *after == rest),
        "with libzstd's fast-path readings allowed, the decoder still refuses or differs: {:?}",
        past.map(|(out, _)| out.len())
    );
    counts.allowed[2] += 1;
}

fn lengths(frame: &[u8], len: usize, counts: &mut Counts) {
    let held = len as u64;
    if let Some(short) = len.checked_sub(1) {
        counts.evaluate(LONGER);
        let ours = decode(frame, short, WINDOW);
        assert_eq!(
            ours.as_ref().err(),
            Some(&Error::Longer { at_least: held }),
            "one byte short of {len}"
        );
    }
    if len < CAPACITY {
        counts.evaluate(SHORTER);
        let ours = decode(frame, len + 1, WINDOW);
        assert_eq!(
            ours.as_ref().err(),
            Some(&Error::Shorter { held }),
            "one byte past {len}"
        );
    }
}

fn up_to(frame: &[u8], (bytes, rest): (&[u8], &[u8]), decoder: &mut Decoder, counts: &mut Counts) {
    counts.evaluate(UP_TO);
    let len = bytes.len();
    for room in [len, len + 1, len + UP_TO_SPARE] {
        let ours = decoder.decode_up_to(frame, room, WINDOW);
        assert!(
            same(&ours, bytes, rest),
            "a frame of {len} bytes decodes otherwise with room for {room}"
        );
    }
    if let Some(short) = len.checked_sub(1) {
        let ours = decoder.decode_up_to(frame, short, WINDOW);
        assert!(
            matches!(ours, Err(Error::Longer { .. })),
            "a frame of {len} bytes decodes into room for one less"
        );
    }
}

fn refuses(frame: &[u8], counts: &mut Counts) {
    let ours = decode(frame, CAPACITY, WINDOW);
    counts.absorb_result(&ours);
    assert!(
        refused(&decode_up_to(frame, CAPACITY, WINDOW)),
        "the decoder takes up to {CAPACITY} bytes from a frame libzstd refuses"
    );
    if let Some(taken) = taken_from_refused(frame) {
        panic!("the decoder takes {taken} bytes from a frame libzstd refuses");
    }
}

pub(crate) fn taken_from_refused(frame: &[u8]) -> Option<usize> {
    let ours = decode(frame, CAPACITY, WINDOW);
    let retry = match &ours {
        Err(Error::Shorter { held }) => usize::try_from(*held).ok(),
        Err(Error::Longer { at_least }) => usize::try_from(*at_least).ok(),
        _ => None,
    };
    [Some(CAPACITY), retry.filter(|len| *len <= CAPACITY)]
        .into_iter()
        .flatten()
        .find(|&len| !refused(&decode(frame, len, WINDOW)))
}
