use std::hint::black_box;
use std::sync::atomic::Ordering;
use std::time::Instant;

mod peak;

use peak::{CURRENT, PEAK};

type Op = Box<dyn FnMut()>;

const KEY: [u8; 32] = *b"whats the Elvish word for friend";
const CONTEXT: &str = "nox sphinx v1 replay tag";
const LTHASH_BYTES: usize = 2048;
const HKDF_INFO: &[u8] = b"handshake session keys";
const HKDF_BYTES: usize = 64;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [imp, op, iters] = args.as_slice() else {
        panic!("usage: blake-ops <impl> <op> <iters>");
    };
    let iters: usize = iters.parse().expect("iters is a number");
    let mut run = select(imp, op).unwrap_or_else(|| panic!("no op {op} for {imp}"));
    PEAK.store(CURRENT.load(Ordering::Relaxed), Ordering::Relaxed);
    let base = CURRENT.load(Ordering::Relaxed);
    let start = Instant::now();
    for _ in 0..iters {
        run();
    }
    let elapsed = start.elapsed().as_nanos();
    println!("heap_peak_bytes {}", PEAK.load(Ordering::Relaxed) - base);
    if iters > 0 {
        println!("wall_ns_per_op {}", elapsed / iters as u128);
    }
}

fn message(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from((i * 151 + 17) % 256).expect("below 256"))
        .collect()
}

fn split(op: &str) -> Option<(&str, usize)> {
    let (name, len) = op.rsplit_once('-')?;
    Some((name, len.parse().ok()?))
}

fn select(imp: &str, op: &str) -> Option<Op> {
    let (name, len) = split(op)?;
    let msg = message(len);
    match imp {
        "ours" => ours(name, msg),
        "official" => official(name, msg),
        "simd" => simd(name, msg),
        _ => None,
    }
}

fn ours(name: &str, msg: Vec<u8>) -> Option<Op> {
    Some(match name {
        "b3-hash" => Box::new(move || {
            black_box(blake3::hash(black_box(&msg)));
        }),
        "b3-keyed" => Box::new(move || {
            black_box(blake3::keyed_hash(&KEY, black_box(&msg)));
        }),
        "b3-derive" => Box::new(move || {
            black_box(blake3::derive_key(CONTEXT, black_box(&msg)));
        }),
        "b3-hasher" => Box::new(move || {
            let mut hasher = blake3::Hasher::new();
            hasher.update(black_box(&msg));
            black_box(hasher.finalize());
        }),
        "b3-lthash" => Box::new(move || {
            let mut out = [0u8; LTHASH_BYTES];
            blake3::hash_xof(black_box(&msg), &mut out);
            black_box(out);
        }),
        "b3-hmac" => Box::new(move || {
            black_box(blake3::hmac(&KEY, black_box(&msg)));
        }),
        "b3-hmac-stream" => Box::new(move || {
            let mut mac = blake3::Hmac::new(&KEY);
            mac.update(black_box(&msg));
            black_box(mac.finalize());
        }),
        "b3-hkdf" => Box::new(move || {
            let mut okm = [0u8; HKDF_BYTES];
            blake3::hkdf(None, black_box(&msg), HKDF_INFO, &mut okm).expect("64 bytes");
            black_box(okm);
        }),
        "b2-mac256" => {
            let key = [7u8; 64];
            Box::new(move || {
                black_box(blake2::blake2b_mac_256(&key, black_box(&msg)));
            })
        }
        "b2-512" => Box::new(move || {
            black_box(blake2::blake2b_512(black_box(&msg)));
        }),
        _ => return None,
    })
}

fn official(name: &str, msg: Vec<u8>) -> Option<Op> {
    use hmac::{KeyInit as HmacKeyInit, Mac as HmacMac, SimpleHmac};
    use official_blake2::digest::consts::U32;
    use official_blake2::digest::{KeyInit, Mac};
    use official_blake2::{Blake2b512, Blake2bMac, Digest};
    Some(match name {
        "b3-hash" => Box::new(move || {
            black_box(official_blake3::hash(black_box(&msg)));
        }),
        "b3-keyed" => Box::new(move || {
            black_box(official_blake3::keyed_hash(&KEY, black_box(&msg)));
        }),
        "b3-derive" => Box::new(move || {
            black_box(official_blake3::derive_key(CONTEXT, black_box(&msg)));
        }),
        "b3-hasher" => Box::new(move || {
            let mut hasher = official_blake3::Hasher::new();
            official_blake3::Hasher::update(&mut hasher, black_box(&msg));
            black_box(official_blake3::Hasher::finalize(&hasher));
        }),
        "b3-lthash" => Box::new(move || {
            let mut out = [0u8; LTHASH_BYTES];
            let mut hasher = official_blake3::Hasher::new();
            official_blake3::Hasher::update(&mut hasher, black_box(&msg));
            hasher.finalize_xof().fill(&mut out);
            black_box(out);
        }),
        "b3-hmac" | "b3-hmac-stream" => Box::new(move || {
            let mut mac = SimpleHmac::<official_blake3::Hasher>::new_from_slice(&KEY)
                .expect("any key length");
            HmacMac::update(&mut mac, black_box(&msg));
            black_box(HmacMac::finalize(mac).into_bytes());
        }),
        "b3-hkdf" => Box::new(move || {
            let mut okm = [0u8; HKDF_BYTES];
            hkdf::SimpleHkdf::<official_blake3::Hasher>::new(None, black_box(&msg))
                .expand(HKDF_INFO, &mut okm)
                .expect("64 bytes");
            black_box(okm);
        }),
        "b2-mac256" => {
            let key = [7u8; 64];
            Box::new(move || {
                let mut mac = <Blake2bMac<U32> as KeyInit>::new_from_slice(&key).expect("64 bytes");
                Mac::update(&mut mac, black_box(&msg));
                black_box(mac.finalize().into_bytes());
            })
        }
        "b2-512" => Box::new(move || {
            black_box(Blake2b512::digest(black_box(&msg)));
        }),
        _ => return None,
    })
}

fn simd(name: &str, msg: Vec<u8>) -> Option<Op> {
    Some(match name {
        "b2-mac256" => {
            let key = [7u8; 64];
            Box::new(move || {
                let hash = blake2b_simd::Params::new()
                    .hash_length(32)
                    .key(&key)
                    .hash(black_box(&msg));
                black_box(hash);
            })
        }
        "b2-512" => Box::new(move || {
            black_box(blake2b_simd::blake2b(black_box(&msg)));
        }),
        _ => return None,
    })
}
