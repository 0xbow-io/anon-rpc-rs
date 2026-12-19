mod peak;

use std::hint::black_box;
use std::io::{Read, Write};
use std::time::{Duration, Instant};

use flate2::Compression;
use flate2::read::ZlibDecoder;
use flate2::write::ZlibEncoder;
use inflate_decoder::{Inflate, Status, Wrapper, decompress};

const CAP_BYTES: usize = 64 << 20;
const ROUNDS: usize = 41;
const LEVELS: [u32; 3] = [1, 6, 9];
const PIECE_BYTES: usize = 16 << 10;
const ROOM_MIN_BYTES: usize = 4 * PIECE_BYTES;

type Run = (&'static str, fn(&[u8]) -> Vec<u8>);

fn ours(stream: &[u8]) -> Vec<u8> {
    let (out, rest) = decompress(Wrapper::Zlib, stream, CAP_BYTES).expect("the consensus decodes");
    assert_eq!(rest.len(), 0, "the consensus is one stream");
    out
}

fn ours_in_pieces(stream: &[u8]) -> Vec<u8> {
    let mut inflate = Inflate::new(Wrapper::Zlib);
    let mut out = Vec::new();
    for piece in stream.chunks(PIECE_BYTES) {
        let mut input = piece;
        while !input.is_empty() {
            let spare_bytes = out.capacity() - out.len();
            let room_bytes = if spare_bytes >= ROOM_MIN_BYTES {
                spare_bytes
            } else {
                out.len().max(ROOM_MIN_BYTES)
            };
            let status = inflate
                .inflate(&mut input, &mut out, room_bytes)
                .expect("decodes");
            if status == Status::StreamEnd {
                return out;
            }
        }
    }
    let status = inflate
        .inflate(&mut &[][..], &mut out, CAP_BYTES)
        .expect("decodes");
    assert_eq!(status, Status::StreamEnd);
    out
}

fn theirs(stream: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    ZlibDecoder::new(stream)
        .read_to_end(&mut out)
        .expect("the consensus decodes");
    out
}

fn median(run: impl Fn() -> Vec<u8>) -> Duration {
    let mut times: Vec<Duration> = (0..ROUNDS)
        .map(|_| {
            #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
            let start = Instant::now();
            black_box(run());
            start.elapsed()
        })
        .collect();
    times.sort_unstable();
    times[ROUNDS / 2]
}

fn main() {
    let path = std::env::args()
        .nth(1)
        .expect("usage: consensus <path to a consensus>");
    let consensus = std::fs::read(&path).expect("the consensus fixture");
    println!("consensus {} bytes from {path}", consensus.len());
    for level in LEVELS {
        let mut encoder = ZlibEncoder::new(Vec::new(), Compression::new(level));
        encoder.write_all(&consensus).expect("compressed");
        let stream = encoder.finish().expect("compressed");
        println!("zlib level {level}: {} bytes", stream.len());
        let runs: [Run; 3] = [
            ("inflate-decoder decompress", ours),
            ("inflate-decoder in pieces", ours_in_pieces),
            ("zlib-rs ZlibDecoder", theirs),
        ];
        for (name, run) in runs {
            let (out, peak_bytes) = peak::peak_bytes_of(|| run(&stream));
            assert_eq!(out, consensus, "{name} decodes the consensus");
            let time = median(|| run(&stream));
            let mib =
                f64::from(u32::try_from(consensus.len()).expect("short")) / f64::from(1 << 20);
            let mib_per_s = mib / time.as_secs_f64();
            println!(
                "  {name:<28} median {:>7.3} ms  {mib_per_s:>7.1} MiB/s  peak heap {peak_bytes} bytes",
                time.as_secs_f64() * 1e3
            );
        }
    }
}
