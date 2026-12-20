#[expect(
    dead_code,
    reason = "the module also serves the dir bench, which uses all of it"
)]
mod peak;

use std::hint::black_box;
use std::io::{Read as _, Write as _};
use std::time::Instant;

use anon_rpc_tor::client::decode_dir_response;

const CONSENSUS_ZST: &[u8] =
    include_bytes!("../../fixtures/dir-2026-12-19/consensus-microdesc.zst");
const MICRODESCS_ZST: &[u8] = include_bytes!("../../fixtures/dir-2026-12-19/microdescs.zst");
const CONSENSUS_LEN: usize = 3_594_933;
const MICRODESCS_LEN: usize = 4_795_243;
const WINDOW_MAX: u64 = 1 << 23;
const ROUNDS: usize = 21;
const ZSTD_LEVEL: i32 = 9;
const ZLIB_LEVEL: u32 = 9;
const XZ_PRESET: u32 = 9;
const USAGE: &str = "usage: encoding [<consensus|microdescs> <x-zstd|deflate|x-tor-lzma> <ours|theirs> <iterations>]";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Encoding {
    Zstd,
    Deflate,
    Lzma,
}

impl Encoding {
    const ALL: [Self; 3] = [Self::Zstd, Self::Deflate, Self::Lzma];

    const fn name(self) -> &'static str {
        match self {
            Self::Zstd => "x-zstd",
            Self::Deflate => "deflate",
            Self::Lzma => "x-tor-lzma",
        }
    }

    fn compress(self, plain: &[u8]) -> Vec<u8> {
        match self {
            Self::Zstd => zstd::bulk::compress(plain, ZSTD_LEVEL).expect("zstd compresses"),
            Self::Deflate => {
                let level = flate2::Compression::new(ZLIB_LEVEL);
                let mut encoder = flate2::write::ZlibEncoder::new(Vec::new(), level);
                encoder.write_all(plain).expect("zlib compresses");
                encoder.finish().expect("zlib compresses")
            }
            Self::Lzma => {
                let mut encoder = liblzma::write::XzEncoder::new(Vec::new(), XZ_PRESET);
                encoder.write_all(plain).expect("xz compresses");
                encoder.finish().expect("xz compresses")
            }
        }
    }
}

fn plain(frame: &[u8], len: usize) -> Vec<u8> {
    zstd_decoder::decode(frame, len, WINDOW_MAX)
        .expect("fixture decodes")
        .0
}

fn response(encoding: Encoding, body: &[u8]) -> Vec<u8> {
    let mut response = format!(
        "HTTP/1.0 200 OK\r\nContent-Encoding: {}\r\n\r\n",
        encoding.name()
    )
    .into_bytes();
    response.extend_from_slice(body);
    response
}

fn ours(response: &[u8]) -> Option<usize> {
    decode_dir_response(response).ok().map(|plain| plain.len())
}

fn theirs(encoding: Encoding, body: &[u8]) -> usize {
    let mut out = Vec::new();
    let read = match encoding {
        Encoding::Zstd => zstd::stream::read::Decoder::new(body)
            .expect("a zstd decoder")
            .read_to_end(&mut out),
        Encoding::Deflate => flate2::read::ZlibDecoder::new(body).read_to_end(&mut out),
        Encoding::Lzma => liblzma::read::XzDecoder::new(body).read_to_end(&mut out),
    };
    read.expect("the body decodes")
}

#[expect(
    clippy::disallowed_methods,
    reason = "a benchmark reads the clock it reports"
)]
fn median_ms(mut run: impl FnMut() -> usize) -> (f64, f64) {
    let mut times = Vec::new();
    for _ in 0..ROUNDS {
        let start = Instant::now();
        black_box(run());
        times.push(start.elapsed());
    }
    times.sort();
    (
        times[ROUNDS / 2].as_secs_f64() * 1e3,
        times[0].as_secs_f64() * 1e3,
    )
}

fn report(doc: &str, plain: &[u8]) {
    for encoding in Encoding::ALL {
        let body = encoding.compress(plain);
        let response = response(encoding, &body);
        println!("{doc} {} body {} bytes", encoding.name(), body.len());
        let (len, peak) = peak::peak_bytes_of(|| theirs(encoding, &body));
        assert_eq!(len, plain.len(), "the oracle restores the document");
        let (median, min) = median_ms(|| theirs(encoding, &body));
        println!("  theirs median {median:>7.3} ms  min {min:>7.3} ms  peak heap {peak:>9} bytes");
        let (len, peak) = peak::peak_bytes_of(|| ours(&response));
        let Some(len) = len else {
            println!("  ours   refuses the encoding");
            continue;
        };
        assert_eq!(len, plain.len(), "the client restores the document");
        let (median, min) = median_ms(|| ours(&response).unwrap_or(0));
        println!("  ours   median {median:>7.3} ms  min {min:>7.3} ms  peak heap {peak:>9} bytes");
    }
}

fn count(args: &[String]) {
    let [doc, encoding, imp, iterations] = args else {
        panic!("{USAGE}");
    };
    let plain = match doc.as_str() {
        "consensus" => plain(CONSENSUS_ZST, CONSENSUS_LEN),
        "microdescs" => plain(MICRODESCS_ZST, MICRODESCS_LEN),
        _ => panic!("{USAGE}"),
    };
    let encoding = Encoding::ALL
        .into_iter()
        .find(|known| known.name() == encoding)
        .expect(USAGE);
    let iterations: u32 = iterations.parse().expect(USAGE);
    let body = encoding.compress(&plain);
    let response = response(encoding, &body);
    let ours_side = match imp.as_str() {
        "ours" => true,
        "theirs" => false,
        _ => panic!("{USAGE}"),
    };
    for _ in 0..iterations {
        let len = if ours_side {
            ours(black_box(&response)).expect("the client decodes the encoding")
        } else {
            theirs(encoding, black_box(&body))
        };
        assert_eq!(len, plain.len(), "the decoder restores the document");
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if !args.is_empty() {
        count(&args);
        return;
    }
    println!(
        "{ROUNDS} rounds each, fixtures of 19 December 2026, decoded through decode_dir_response:"
    );
    report("consensus", &plain(CONSENSUS_ZST, CONSENSUS_LEN));
    report("microdescs", &plain(MICRODESCS_ZST, MICRODESCS_LEN));
}
