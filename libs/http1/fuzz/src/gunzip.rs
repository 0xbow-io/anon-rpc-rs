use std::io::{ErrorKind, Read, Write};

use flate2::read::MultiGzDecoder;
use flate2::{Compression, GzBuilder};
use http1::{
    CodingError, DECODED_BYTES_FREE, DECODED_PER_WIRE_MAX, DECODED_STEP_BYTES_MAX, Gunzip,
};
use inflate_decoder::Error as InflateError;

use crate::Counts;

const SEED_BYTES: usize = 8;
const MEMBERS_MAX: u64 = 3;
const REPEATS_MAX: u64 = 400;
const PIECE_BYTES_MAX: u64 = 4096;
const BOMB_BYTES_MAX: u64 = 3 << 20;
const STEPS_MAX: usize = 1 << 20;
const FIELD_BYTES_MAX: usize = 40;
const WHOLE_READ_FAULTS: [InflateError; 6] = [
    InflateError::HeaderCheck,
    InflateError::Method,
    InflateError::HeaderFlags,
    InflateError::HeaderCrc,
    InflateError::DataCheck,
    InflateError::LengthCheck,
];
const RATIOS: [u64; 4] = [1, 8, DECODED_PER_WIRE_MAX, u64::MAX];

struct Draws(u64);

impl Draws {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % bound.max(1)
    }

    fn index(&mut self, bound: usize) -> usize {
        usize::try_from(self.below(u64::try_from(bound).expect("a bound"))).expect("an index")
    }
}

fn field(draws: &mut Draws, raw: &[u8]) -> Option<Vec<u8>> {
    if draws.below(2) == 0 {
        return None;
    }
    let length = draws.index(FIELD_BYTES_MAX.min(raw.len()) + 1);
    Some(raw[..length].iter().map(|byte| byte | 1).collect())
}

fn member(draws: &mut Draws, raw: &[u8], counts: &mut Counts) -> Vec<u8> {
    let repeats = 1 + draws.below(REPEATS_MAX);
    let payload = if draws.below(8) == 0 {
        vec![0; usize::try_from(draws.below(BOMB_BYTES_MAX)).expect("a length")]
    } else {
        raw.repeat(usize::try_from(repeats).expect("a count"))
    };
    let mut builder = GzBuilder::new().mtime(u32::try_from(draws.below(1 << 32)).expect("a time"));
    let (name, comment) = (field(draws, raw), field(draws, raw));
    if name.is_some() || comment.is_some() {
        counts.hit("gunzip header fields");
    }
    if let Some(name) = name {
        builder = builder.filename(name);
    }
    if let Some(comment) = comment {
        builder = builder.comment(comment);
    }
    if draws.below(2) == 0 {
        builder = builder.extra(raw[..draws.index(raw.len() + 1)].to_vec());
    }
    let level = u32::try_from(draws.below(10)).expect("a level");
    let mut encoder = builder.write(Vec::new(), Compression::new(level));
    encoder
        .write_all(&payload)
        .expect("an encoder writes to memory");
    encoder.finish().expect("an encoder finishes in memory")
}

fn stream(draws: &mut Draws, raw: &[u8], counts: &mut Counts) -> Vec<u8> {
    if draws.below(8) == 0 {
        return raw.to_vec();
    }
    let members = 1 + draws.below(MEMBERS_MAX);
    if members > 1 {
        counts.hit("gunzip multi-member");
    }
    let mut stream = Vec::new();
    for _ in 0..members {
        stream.extend(member(draws, raw, counts));
    }
    match draws.below(6) {
        0 => stream.truncate(draws.index(stream.len() + 1)),
        1 if !stream.is_empty() => {
            let at = draws.index(stream.len());
            stream[at] ^= 1 << draws.below(8);
        }
        2 => stream.extend_from_slice(&raw[..draws.index(raw.len() + 1)]),
        _ => {}
    }
    stream
}

struct Ours {
    out: Vec<u8>,
    result: Result<(), CodingError>,
    wire_bytes: usize,
}

fn ours(draws: &mut Draws, stream: &[u8], ratio: u64) -> Ours {
    let mut gunzip = Gunzip::new(ratio);
    let (mut out, mut at) = (Vec::new(), 0);
    for _ in 0..STEPS_MAX {
        if at == stream.len() {
            return Ours {
                result: gunzip.finish(),
                out,
                wire_bytes: at,
            };
        }
        let piece = (stream.len() - at)
            .min(1 + draws.index(usize::try_from(PIECE_BYTES_MAX).expect("a piece")));
        let mut input = &stream[at..at + piece];
        let before = out.len();
        let decoded = gunzip.decode(&mut input, &mut out);
        assert!(
            out.len() - before <= DECODED_STEP_BYTES_MAX,
            "a step writes at most its bound"
        );
        at += piece - input.len();
        if let Err(error) = decoded {
            return Ours {
                out,
                result: Err(error),
                wire_bytes: at,
            };
        }
        assert!(
            input.len() < piece || out.len() > before,
            "a step takes input or writes output"
        );
    }
    panic!("the stream took more than {STEPS_MAX} steps");
}

fn judge(stream: &[u8], ratio: u64, ours: &Ours, counts: &mut Counts) {
    let mut theirs = Vec::new();
    let verdict = MultiGzDecoder::new(stream).read_to_end(&mut theirs);
    let shorter = ours.out.len().min(theirs.len());
    assert_eq!(
        ours.out[..shorter],
        theirs[..shorter],
        "the outputs agree as far as both go"
    );
    let allowed = u64::try_from(ours.wire_bytes)
        .expect("a length")
        .saturating_mul(ratio)
        .max(DECODED_BYTES_FREE);
    match (&ours.result, &verdict) {
        (Ok(()), _) if stream.is_empty() => {
            assert!(ours.out.is_empty(), "an empty body decodes to nothing");
            counts.hit("gunzip empty");
        }
        (Ok(()), Ok(_)) => {
            assert_eq!(
                ours.out.len(),
                theirs.len(),
                "a whole stream decodes the same"
            );
            counts.hit("gunzip decoded");
        }
        (Err(CodingError::TooLarge), _) => {
            assert!(
                u64::try_from(ours.out.len()).expect("a length") > allowed,
                "too large only past the bound"
            );
            counts.hit("gunzip too large");
        }
        (Err(CodingError::Truncated), Err(error)) if error.kind() == ErrorKind::UnexpectedEof => {
            counts.hit("gunzip truncated");
        }
        (Err(CodingError::Corrupt(fault)), Err(error))
            if error.kind() != ErrorKind::UnexpectedEof || WHOLE_READ_FAULTS.contains(fault) =>
        {
            counts.hit("gunzip corrupt");
        }
        (ours_result, theirs_result) => {
            panic!("ours {ours_result:?} and flate2 {theirs_result:?} differ on {stream:02x?}")
        }
    }
    if ours.result != Err(CodingError::TooLarge) {
        assert!(
            u64::try_from(ours.out.len()).expect("a length") <= allowed,
            "the output stays within the bound"
        );
    }
}

pub fn check_gunzip(data: &[u8], counts: &mut Counts) {
    let mut seed = [0u8; SEED_BYTES];
    let head = data.len().min(SEED_BYTES);
    seed[..head].copy_from_slice(&data[..head]);
    let raw = data.get(SEED_BYTES..).unwrap_or_default();
    let mut draws = Draws(u64::from_le_bytes(seed) | 1);
    let ratio = RATIOS[draws.index(RATIOS.len())];
    let stream = stream(&mut draws, raw, counts);
    let ours = ours(&mut draws, &stream, ratio);
    judge(&stream, ratio, &ours, counts);
    counts.inputs += 1;
}
