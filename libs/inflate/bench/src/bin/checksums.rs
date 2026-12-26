use std::hint::black_box;
use std::time::Instant;

use inflate_decoder::checksums;

const ROUNDS: usize = 21;
const SIZES: [usize; 5] = [64, 509, 16 << 10, 256 << 10, 1 << 20];
const WORK_BYTES: usize = 32 << 20;
const ITERS_MAX: usize = 1 << 20;
const NS_PER_S_PER_MIB: f64 = 1e9 / 1_048_576.0;
const _: () = assert!(ROUNDS % 2 == 1);
const _: () = assert!(WORK_BYTES >= 1 << 20);

type Sum = (&'static str, fn(u32, &[u8]) -> u32);

const CRC32: [Sum; 3] = [
    ("inflate-decoder", checksums::crc32),
    ("zlib-rs 0.6.9", |crc, bytes| {
        zlib_rs::crc32::crc32(crc, bytes)
    }),
    ("crc32fast 1.5.6", |crc, bytes| {
        let mut hasher = crc32fast::Hasher::new_with_initial(crc);
        hasher.update(bytes);
        hasher.finalize()
    }),
];

const ADLER32: [Sum; 3] = [
    ("inflate-decoder", checksums::adler32),
    ("zlib-rs 0.6.9", |check, bytes| {
        zlib_rs::adler32::adler32(check, bytes)
    }),
    ("adler2 2.0.1", |check, bytes| {
        let mut adler = adler2::Adler32::from_checksum(check);
        adler.write_slice(bytes);
        adler.checksum()
    }),
];

fn time_ns(sum: fn(u32, &[u8]) -> u32, bytes: &[u8], iterations: usize) -> f64 {
    #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
    let start = Instant::now();
    let mut check = 1u32;
    for _ in 0..iterations {
        check = sum(black_box(check), black_box(bytes));
    }
    black_box(check);
    let elapsed = start.elapsed().as_nanos();
    let elapsed = u32::try_from(elapsed).map_or(f64::from(u32::MAX), f64::from);
    let iterations = u32::try_from(iterations).expect("iterations fit u32");
    elapsed / f64::from(iterations)
}

fn measure(kind: &str, sums: &[Sum; 3], data: &[u8]) {
    for &len in &SIZES {
        let bytes = &data[..len];
        let first = sums[0].1(1, bytes);
        for (name, sum) in sums {
            assert_eq!(sum(1, bytes), first, "{name} agrees on {len} bytes");
        }
        let iterations = (WORK_BYTES / len).clamp(1, ITERS_MAX);
        let mut times = [[0f64; ROUNDS]; 3];
        for round in 0..ROUNDS {
            for (slot, (_, sum)) in times.iter_mut().zip(sums) {
                slot[round] = time_ns(*sum, bytes, iterations);
            }
        }
        for (slot, (name, _)) in times.iter_mut().zip(sums) {
            slot.sort_by(f64::total_cmp);
            let mib_s = |ns: f64| {
                f64::from(u32::try_from(len).expect("len fits u32")) / ns * NS_PER_S_PER_MIB
            };
            println!(
                "| {kind} | {len} | {name} | {:.1} | {:.1} | {:.0} | {:.0} |",
                slot[0],
                slot[ROUNDS / 2],
                mib_s(slot[0]),
                mib_s(slot[ROUNDS / 2]),
            );
        }
    }
}

fn main() {
    let len_max = SIZES[SIZES.len() - 1];
    let data: Vec<u8> = (0..len_max)
        .map(|i| u8::try_from((i * 131 + i / 7) % 251).expect("below 251"))
        .collect();
    println!(
        "| checksum | bytes | implementation | best ns | median ns | best MiB/s | median MiB/s |"
    );
    println!("|---|---:|---|---:|---:|---:|---:|");
    measure("CRC-32", &CRC32, &data);
    measure("Adler-32", &ADLER32, &data);
}
