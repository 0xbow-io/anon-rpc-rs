mod peak;

use std::hint::black_box;
use std::io::{Read, Write};
use std::time::{Duration, Instant};

use flate2::read::{GzDecoder, ZlibDecoder};
use flate2::write::{GzEncoder, ZlibEncoder};
use flate2::{Compression, Decompress, FlushDecompress, Status as TheirStatus};
use inflate_decoder::{Inflate, Status, Wrapper, decompress};

const USAGE: &str =
    "usage: consensus <path to a consensus> [<ours|theirs> <zlib1|zlib6|zlib9|gzip6> <iterations>]";
const CAP_BYTES: usize = 64 << 20;
const ROUNDS: usize = 41;
const LEVELS: [u32; 3] = [1, 6, 9];
const PIECE_BYTES: usize = 16 << 10;
const ROOM_MIN_BYTES: usize = 4 * PIECE_BYTES;
const GROW_MIN_BYTES: usize = 4 << 10;
const PASSES_MAX: usize = 64;

type Run = (&'static str, fn(&[u8]) -> Vec<u8>);

fn ours(wrapper: Wrapper, stream: &[u8]) -> Vec<u8> {
    let (out, rest) = decompress(wrapper, stream, CAP_BYTES).expect("the consensus decodes");
    assert_eq!(rest.len(), 0, "the consensus is one stream");
    out
}

fn ours_in_pieces(wrapper: Wrapper, stream: &[u8]) -> Vec<u8> {
    let mut inflate = Inflate::new(wrapper);
    let mut out = Vec::new();
    let mut pieces = stream.chunks(PIECE_BYTES);
    let mut input: &[u8] = &[];
    for _ in 0..stream.len() {
        if input.is_empty() {
            input = pieces.next().unwrap_or_default();
        }
        let spare_bytes = out.capacity() - out.len();
        let room_bytes = if spare_bytes >= ROOM_MIN_BYTES {
            spare_bytes
        } else {
            (out.len() + ROOM_MIN_BYTES).next_power_of_two() - out.len()
        };
        let status = inflate
            .inflate(&mut input, &mut out, room_bytes)
            .expect("the consensus decodes");
        if status == Status::StreamEnd {
            return out;
        }
    }
    panic!("the stream did not end");
}

fn theirs_reader(wrapper: Wrapper, stream: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let read = match wrapper {
        Wrapper::Zlib => ZlibDecoder::new(stream).read_to_end(&mut out),
        Wrapper::Gzip => GzDecoder::new(stream).read_to_end(&mut out),
    };
    read.expect("the consensus decodes");
    out
}

fn theirs_one_shot(wrapper: Wrapper, stream: &[u8]) -> Vec<u8> {
    let mut decoder = match wrapper {
        Wrapper::Zlib => Decompress::new(true),
        Wrapper::Gzip => Decompress::new_gzip(15),
    };
    let mut out = Vec::new();
    for _ in 0..PASSES_MAX {
        out.reserve_exact(out.len().max(GROW_MIN_BYTES));
        let taken = usize::try_from(decoder.total_in()).expect("taken");
        let status = decoder
            .decompress_vec(&stream[taken..], &mut out, FlushDecompress::Finish)
            .expect("the consensus decodes");
        if status == TheirStatus::StreamEnd {
            return out;
        }
    }
    panic!("the stream did not end");
}

fn compressed(wrapper: Wrapper, level: u32, consensus: &[u8]) -> Vec<u8> {
    let level = Compression::new(level);
    match wrapper {
        Wrapper::Zlib => {
            let mut encoder = ZlibEncoder::new(Vec::new(), level);
            encoder.write_all(consensus).expect("compressed");
            encoder.finish().expect("compressed")
        }
        Wrapper::Gzip => {
            let mut encoder = GzEncoder::new(Vec::new(), level);
            encoder.write_all(consensus).expect("compressed");
            encoder.finish().expect("compressed")
        }
    }
}

fn measure(name: &str, runs: &[Run], stream: &[u8], consensus: &[u8]) {
    let mut times = vec![Vec::new(); runs.len()];
    for _ in 0..ROUNDS {
        for ((_, run), times) in runs.iter().zip(&mut times) {
            #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
            let start = Instant::now();
            black_box(run(black_box(stream)));
            times.push(start.elapsed());
        }
    }
    println!("{name}: {} bytes", stream.len());
    for ((label, run), times) in runs.iter().zip(&mut times) {
        let (out, peak_bytes) = peak::peak_bytes_of(|| run(stream));
        assert_eq!(out, consensus, "{label} decodes the consensus");
        times.sort_unstable();
        let ms = |time: Duration| time.as_secs_f64() * 1e3;
        println!(
            "  {label:<28} median {:>7.3} ms  min {:>7.3} ms  peak heap {peak_bytes} bytes",
            ms(times[ROUNDS / 2]),
            ms(times[0])
        );
    }
}

fn count(consensus: &[u8], args: &[String]) {
    let [decoder, stream, iterations] = args else {
        panic!("{USAGE}");
    };
    let (wrapper, level) = match stream.as_str() {
        "zlib1" => (Wrapper::Zlib, 1),
        "zlib6" => (Wrapper::Zlib, 6),
        "zlib9" => (Wrapper::Zlib, 9),
        "gzip6" => (Wrapper::Gzip, 6),
        _ => panic!("{USAGE}"),
    };
    let iterations: u32 = iterations.parse().expect("an iteration count");
    let input = compressed(wrapper, level, consensus);
    let run: fn(Wrapper, &[u8]) -> Vec<u8> = match decoder.as_str() {
        "ours" => ours,
        "theirs" => theirs_one_shot,
        _ => panic!("{USAGE}"),
    };
    for _ in 0..iterations {
        let out = run(wrapper, black_box(&input));
        assert_eq!(
            out.len(),
            consensus.len(),
            "the decoder restores the consensus"
        );
        black_box(out);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = args.get(1).expect(USAGE);
    let consensus = std::fs::read(path).expect("the consensus fixture");
    if let Some(rest) = args.get(2..).filter(|rest| !rest.is_empty()) {
        count(&consensus, rest);
        return;
    }
    println!("consensus {} bytes from {path}", consensus.len());
    let zlib: [Run; 4] = [
        ("inflate-decoder decompress", |s| ours(Wrapper::Zlib, s)),
        ("inflate-decoder in pieces", |s| {
            ours_in_pieces(Wrapper::Zlib, s)
        }),
        ("zlib-rs Decompress", |s| theirs_one_shot(Wrapper::Zlib, s)),
        ("zlib-rs ZlibDecoder", |s| theirs_reader(Wrapper::Zlib, s)),
    ];
    for level in LEVELS {
        let stream = compressed(Wrapper::Zlib, level, &consensus);
        measure(&format!("zlib level {level}"), &zlib, &stream, &consensus);
    }
    let gzip: [Run; 4] = [
        ("inflate-decoder decompress", |s| ours(Wrapper::Gzip, s)),
        ("inflate-decoder in pieces", |s| {
            ours_in_pieces(Wrapper::Gzip, s)
        }),
        ("zlib-rs Decompress", |s| theirs_one_shot(Wrapper::Gzip, s)),
        ("zlib-rs GzDecoder", |s| theirs_reader(Wrapper::Gzip, s)),
    ];
    let stream = compressed(Wrapper::Gzip, 6, &consensus);
    measure("gzip level 6", &gzip, &stream, &consensus);
}
