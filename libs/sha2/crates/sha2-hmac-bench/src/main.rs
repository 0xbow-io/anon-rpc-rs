use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

struct Counting;

static CURRENT: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

// SAFETY: every call forwards to the system allocator with the caller's layout and pointer, and
// only adds atomic counters around it.
#[expect(unsafe_code, reason = "a global allocator is an unsafe trait")]
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let now = CURRENT.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
        PEAK.fetch_max(now, Ordering::Relaxed);
        // SAFETY: the caller's contract for `alloc` is the system allocator's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        CURRENT.fetch_sub(layout.size(), Ordering::Relaxed);
        // SAFETY: `ptr` came from `alloc` above with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

mod kdf;

type Op = Box<dyn FnMut()>;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [imp, op, iters] = args.as_slice() else {
        panic!("usage: sha2-ops <impl> <op> <iters>");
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

fn select(imp: &str, op: &str) -> Option<Op> {
    if kdf::is_kdf(op) {
        return kdf::select(imp, op);
    }
    match imp {
        "ours" => ours(op),
        "sha2" => rustcrypto(op),
        #[cfg(not(target_arch = "wasm32"))]
        "ring" => ring_ops(op),
        _ => None,
    }
}

fn message(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from((i * 151 + 17) % 256).expect("below 256"))
        .collect()
}

fn split(op: &str) -> Option<(&str, usize)> {
    let (name, len) = op.rsplit_once('-')?;
    let len = len.parse().ok()?;
    let output = name.starts_with("hkdf") || name.starts_with("mgf1");
    (!output || len <= OUT_MAX).then_some((name, len))
}

const KEY: [u8; 32] = [0x0b; 32];
const SALT: &[u8] = b"privacy-pools salt";
const INFO: &[u8] = b"privacy-pools info";
const OUT_MAX: usize = 1024;

fn ours(op: &str) -> Option<Op> {
    use sha2_hmac as s;
    if op.starts_with("compress") {
        return our_compression(op);
    }
    let (name, len) = split(op)?;
    let m = message(len);
    Some(match name {
        "sha224" => Box::new(move || {
            black_box(s::sha224(black_box(&m)));
        }),
        "sha256" => Box::new(move || {
            black_box(s::sha256(black_box(&m)));
        }),
        "sha384" => Box::new(move || {
            black_box(s::sha384(black_box(&m)));
        }),
        "sha512" => Box::new(move || {
            black_box(s::sha512(black_box(&m)));
        }),
        "sha512_256" => Box::new(move || {
            black_box(s::sha512_256(black_box(&m)));
        }),
        "sha512x3" => Box::new(move || {
            let mut h = s::Sha512::new();
            h.update(black_box(&m[..32]));
            h.update(&m[32..64]);
            h.update(&m[64..]);
            black_box(h.finalize());
        }),
        _ => return our_macs(name, len, m),
    })
}

fn our_macs(name: &str, len: usize, m: Vec<u8>) -> Option<Op> {
    use sha2_hmac as s;
    Some(match name {
        "hmac256" => Box::new(move || {
            black_box(s::hmac::<s::Sha256>(black_box(&KEY), black_box(&m)));
        }),
        "hmac512" => Box::new(move || {
            black_box(s::hmac::<s::Sha512>(black_box(&KEY), black_box(&m)));
        }),
        "hmac256keyed" => {
            let keyed = s::Hmac::<s::Sha256>::new(&KEY);
            Box::new(move || {
                let mut mac = black_box(&keyed).clone();
                mac.update(black_box(&m));
                black_box(mac.finalize());
            })
        }
        "hmac256s" => Box::new(move || {
            let mut mac = s::Hmac::<s::Sha256>::new(black_box(&KEY));
            mac.update(black_box(&m));
            black_box(mac.finalize());
        }),
        "pbkdf2_256" => Box::new(move || {
            let mut derived = [0u8; 32];
            pbkdf2::pbkdf2::<s::Sha256>(
                black_box(&KEY),
                SALT,
                u32::try_from(len).expect("the iterations fit a u32"),
                &mut derived,
            )
            .expect("within the bound");
            black_box(derived);
        }),
        "hkdf256" => Box::new(move || {
            let hkdf = provisional_hkdf::Hkdf::<s::Sha256>::new(Some(SALT), black_box(&KEY));
            let mut okm = [0u8; OUT_MAX];
            hkdf.expand(INFO, &mut okm[..len])
                .expect("within the bound");
            black_box(okm);
        }),
        "mgf1-256" => Box::new(move || {
            let mut mask = [0u8; OUT_MAX];
            s::mgf1::<s::Sha256>(black_box(&KEY), &mut mask[..len]).expect("within the bound");
            black_box(mask);
        }),
        "mgf1-512" => Box::new(move || {
            let mut mask = [0u8; OUT_MAX];
            s::mgf1::<s::Sha512>(black_box(&KEY), &mut mask[..len]).expect("within the bound");
            black_box(mask);
        }),
        _ => return None,
    })
}

fn our_compression(op: &str) -> Option<Op> {
    use sha2_hmac as s;
    Some(match op {
        "compress256" => {
            let block = [[0x5au8; 64]];
            let mut state = s::SHA256_IV;
            Box::new(move || {
                s::sha256_compress(black_box(&mut state), black_box(&block));
            })
        }
        "compress256-portable" => {
            let block = [[0x5au8; 64]];
            let mut state = s::SHA256_IV;
            Box::new(move || {
                s::sha256_compress_portable(black_box(&mut state), black_box(&block));
            })
        }
        "compress512" => {
            let block = [[0x5au8; 128]];
            let mut state = s::SHA512_IV;
            Box::new(move || {
                s::sha512_compress(black_box(&mut state), black_box(&block));
            })
        }
        "compress512-portable" => {
            let block = [[0x5au8; 128]];
            let mut state = s::SHA512_IV;
            Box::new(move || {
                s::sha512_compress_portable(black_box(&mut state), black_box(&block));
            })
        }
        _ => return None,
    })
}

fn rustcrypto_keyed(m: Vec<u8>) -> Op {
    use hmac::{KeyInit as _, Mac as _};
    let keyed = hmac::Hmac::<sha2::Sha256>::new_from_slice(&KEY).expect("any key");
    Box::new(move || {
        let mut mac = black_box(&keyed).clone();
        mac.update(black_box(&m));
        black_box(mac.finalize().into_bytes());
    })
}

fn rustcrypto(op: &str) -> Option<Op> {
    use hmac::{KeyInit as _, Mac as _};
    use sha2::Digest as _;
    match op {
        "compress256" => {
            let block = [[0x5au8; 64]];
            let mut state = sha2_hmac::SHA256_IV;
            return Some(Box::new(move || {
                sha2::block_api::compress256(black_box(&mut state), black_box(&block));
            }));
        }
        "compress512" => {
            let block = [[0x5au8; 128]];
            let mut state = sha2_hmac::SHA512_IV;
            return Some(Box::new(move || {
                sha2::block_api::compress512(black_box(&mut state), black_box(&block));
            }));
        }
        _ => {}
    }
    let (name, len) = split(op)?;
    let m = message(len);
    Some(match name {
        "sha224" => Box::new(move || {
            black_box(sha2::Sha224::digest(black_box(&m)));
        }),
        "sha256" => Box::new(move || {
            black_box(sha2::Sha256::digest(black_box(&m)));
        }),
        "sha384" => Box::new(move || {
            black_box(sha2::Sha384::digest(black_box(&m)));
        }),
        "sha512" => Box::new(move || {
            black_box(sha2::Sha512::digest(black_box(&m)));
        }),
        "sha512_256" => Box::new(move || {
            black_box(sha2::Sha512_256::digest(black_box(&m)));
        }),
        "sha512x3" => Box::new(move || {
            let mut h = sha2::Sha512::new();
            h.update(black_box(&m[..32]));
            h.update(&m[32..64]);
            h.update(&m[64..]);
            black_box(h.finalize());
        }),
        "hmac256" => Box::new(move || {
            let mut mac =
                hmac::Hmac::<sha2::Sha256>::new_from_slice(black_box(&KEY)).expect("any key");
            mac.update(black_box(&m));
            black_box(mac.finalize().into_bytes());
        }),
        "hmac512" => Box::new(move || {
            let mut mac =
                hmac::Hmac::<sha2::Sha512>::new_from_slice(black_box(&KEY)).expect("any key");
            mac.update(black_box(&m));
            black_box(mac.finalize().into_bytes());
        }),
        "hmac256keyed" => rustcrypto_keyed(m),
        "hkdf256" => Box::new(move || {
            let hkdf = hkdf::Hkdf::<sha2::Sha256>::new(Some(SALT), black_box(&KEY));
            let mut okm = [0u8; OUT_MAX];
            hkdf.expand(INFO, &mut okm[..len])
                .expect("within the bound");
            black_box(okm);
        }),
        _ => return None,
    })
}

#[cfg(not(target_arch = "wasm32"))]
fn ring_ops(op: &str) -> Option<Op> {
    use ring::{digest, hkdf, hmac};
    let (name, len) = split(op)?;
    let m = message(len);
    let algorithm = match name {
        "sha256" => &digest::SHA256,
        "sha384" => &digest::SHA384,
        "sha512" => &digest::SHA512,
        "sha512_256" => &digest::SHA512_256,
        "hmac256" => {
            return Some(Box::new(move || {
                let key = hmac::Key::new(hmac::HMAC_SHA256, black_box(&KEY));
                black_box(hmac::sign(&key, black_box(&m)));
            }));
        }
        "hmac512" => {
            return Some(Box::new(move || {
                let key = hmac::Key::new(hmac::HMAC_SHA512, black_box(&KEY));
                black_box(hmac::sign(&key, black_box(&m)));
            }));
        }
        "hmac256keyed" => {
            let key = hmac::Key::new(hmac::HMAC_SHA256, &KEY);
            return Some(Box::new(move || {
                black_box(hmac::sign(black_box(&key), black_box(&m)));
            }));
        }
        "hkdf256" => {
            return Some(Box::new(move || {
                let prk = hkdf::Salt::new(hkdf::HKDF_SHA256, SALT).extract(black_box(&KEY));
                let mut okm = [0u8; OUT_MAX];
                prk.expand(&[INFO], Len(len))
                    .expect("within the bound")
                    .fill(&mut okm[..len])
                    .expect("the length matches");
                black_box(okm);
            }));
        }
        _ => return None,
    };
    Some(Box::new(move || {
        black_box(digest::digest(algorithm, black_box(&m)));
    }))
}

#[cfg(not(target_arch = "wasm32"))]
struct Len(usize);

#[cfg(not(target_arch = "wasm32"))]
impl ring::hkdf::KeyType for Len {
    fn len(&self) -> usize {
        self.0
    }
}
