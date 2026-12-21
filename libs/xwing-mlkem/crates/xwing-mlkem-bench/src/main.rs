use std::hint::black_box;
use std::time::Instant;

use ml_kem::mlkem768 as mlkem;
use ml_kem_reference::{Decapsulate, KeyExport};

const POOL: usize = 8;

fn seeds(n: usize) -> Vec<[u8; 64]> {
    (0..n)
        .map(|i| core::array::from_fn(|j| u8::try_from((i * 131 + j * 7) % 251).unwrap()))
        .collect()
}

fn messages(n: usize) -> Vec<[u8; 32]> {
    (0..n)
        .map(|i| core::array::from_fn(|j| u8::try_from((i * 17 + j * 29 + 5) % 253).unwrap()))
        .collect()
}

fn ours(op: &str) -> Box<dyn FnMut(usize)> {
    let dks: Vec<mlkem::DecapsulationKey> = seeds(POOL)
        .iter()
        .map(mlkem::DecapsulationKey::from_seed)
        .collect();
    let eks: Vec<[u8; mlkem::ENCAPSULATION_KEY_LEN]> = dks
        .iter()
        .map(|k| *k.encapsulation_key().as_bytes())
        .collect();
    let dk_bytes: Vec<[u8; mlkem::DECAPSULATION_KEY_LEN]> =
        dks.iter().map(mlkem::DecapsulationKey::to_bytes).collect();
    let ms = messages(POOL);
    let cts: Vec<mlkem::Ciphertext> = dks
        .iter()
        .zip(&ms)
        .map(|(k, m)| k.encapsulation_key().encapsulate_derand(m).0)
        .collect();
    let seeds = seeds(POOL);
    match op {
        "keygen" => Box::new(move |i| {
            black_box(mlkem::DecapsulationKey::from_seed(black_box(&seeds[i])));
        }),
        "encaps" => Box::new(move |i| {
            let ek = mlkem::EncapsulationKey::from_bytes(black_box(&eks[i])).unwrap();
            black_box(ek.encapsulate_derand(black_box(&ms[i])));
        }),
        "encaps-cached" => Box::new(move |i| {
            black_box(
                dks[i]
                    .encapsulation_key()
                    .encapsulate_derand(black_box(&ms[i])),
            );
        }),
        "decaps" => Box::new(move |i| {
            let dk = mlkem::DecapsulationKey::from_bytes(black_box(&dk_bytes[i])).unwrap();
            black_box(dk.decapsulate(black_box(&cts[i])));
        }),
        "decaps-cached" => Box::new(move |i| {
            black_box(dks[i].decapsulate(black_box(&cts[i])));
        }),
        "expand" => Box::new(move |i| {
            black_box(mlkem::DecapsulationKey::from_bytes(black_box(&dk_bytes[i])).unwrap());
        }),
        op if op.starts_with("1024-") => mlkem1024_ours(op),
        "keccak" => {
            let mut state = [0u64; 25];
            Box::new(move |_| {
                ml_kem::keccak::keccak_f1600(black_box(&mut state));
            })
        }
        "keccak-x2" => {
            let mut a = [0u64; 25];
            let mut b = [1u64; 25];
            Box::new(move |_| {
                ml_kem::keccak::x2::keccak_f1600_x2(black_box(&mut a), black_box(&mut b));
            })
        }
        _ => panic!("unknown op {op}"),
    }
}

fn mlkem1024_ours(op: &str) -> Box<dyn FnMut(usize)> {
    use ml_kem::mlkem1024 as k;
    let seeds = seeds(POOL);
    let dks: Vec<k::DecapsulationKey> = seeds.iter().map(k::DecapsulationKey::from_seed).collect();
    let eks: Vec<[u8; k::ENCAPSULATION_KEY_LEN]> = dks
        .iter()
        .map(|d| *d.encapsulation_key().as_bytes())
        .collect();
    let dk_bytes: Vec<[u8; k::DECAPSULATION_KEY_LEN]> =
        dks.iter().map(k::DecapsulationKey::to_bytes).collect();
    let ms = messages(POOL);
    let cts: Vec<k::Ciphertext> = dks
        .iter()
        .zip(&ms)
        .map(|(d, m)| d.encapsulation_key().encapsulate_derand(m).0)
        .collect();
    match op {
        "1024-keygen" => Box::new(move |i| {
            black_box(k::DecapsulationKey::from_seed(black_box(&seeds[i])));
        }),
        "1024-encaps" => Box::new(move |i| {
            let ek = k::EncapsulationKey::from_bytes(black_box(&eks[i])).unwrap();
            black_box(ek.encapsulate_derand(black_box(&ms[i])));
        }),
        "1024-encaps-cached" => Box::new(move |i| {
            black_box(
                dks[i]
                    .encapsulation_key()
                    .encapsulate_derand(black_box(&ms[i])),
            );
        }),
        "1024-decaps" => Box::new(move |i| {
            let dk = k::DecapsulationKey::from_bytes(black_box(&dk_bytes[i])).unwrap();
            black_box(dk.decapsulate(black_box(&cts[i])));
        }),
        "1024-decaps-cached" => Box::new(move |i| {
            black_box(dks[i].decapsulate(black_box(&cts[i])));
        }),
        _ => panic!("unknown op {op}"),
    }
}

macro_rules! libcrux_impl {
    ($name:ident, $set:ident, $kp:ident, $ct:ident, $prefix:literal, $($path:ident)::+
     $(, unpacked = $($unpacked:ident)::+)?) => {
        fn $name(op: &str) -> Box<dyn FnMut(usize)> {
            use libcrux_ml_kem::$set::{$ct, $kp};
            use $($path)::+ as lc;
            let Some(op) = op.strip_prefix($prefix) else {
                panic!("unknown op {op}");
            };
            let seeds = seeds(POOL);
            let ms = messages(POOL);
            let pairs: Vec<$kp> = seeds.iter().map(|s| lc::generate_key_pair(*s)).collect();
            let cts: Vec<$ct> = pairs
                .iter()
                .zip(&ms)
                .map(|(p, m)| lc::encapsulate(p.public_key(), *m).0)
                .collect();
            match op {
                "keygen" => Box::new(move |i| {
                    black_box(lc::generate_key_pair(black_box(seeds[i])));
                }),
                "encaps" => Box::new(move |i| {
                    let pk = black_box(pairs[i].public_key());
                    assert!(libcrux_ml_kem::$set::validate_public_key(pk));
                    black_box(lc::encapsulate(pk, black_box(ms[i])));
                }),
                "decaps" => Box::new(move |i| {
                    let sk = black_box(pairs[i].private_key());
                    black_box(lc::decapsulate(sk, black_box(&cts[i])));
                }),
                $("decaps-cached" => {
                    use $($unpacked)::+ as un;
                    let keys: Vec<_> = seeds.iter().map(|s| un::generate_key_pair(*s)).collect();
                    Box::new(move |i| {
                        black_box(un::decapsulate(&keys[i], black_box(&cts[i])));
                    })
                })?
                _ => panic!("unknown op {op}"),
            }
        }
    };
}

libcrux_impl!(
    libcrux,
    mlkem768,
    MlKem768KeyPair,
    MlKem768Ciphertext,
    "",
    libcrux_ml_kem::mlkem768
);
libcrux_impl!(
    libcrux_portable,
    mlkem768,
    MlKem768KeyPair,
    MlKem768Ciphertext,
    "",
    libcrux_ml_kem::mlkem768::portable,
    unpacked = libcrux_ml_kem::mlkem768::portable::unpacked
);
#[cfg(target_arch = "aarch64")]
libcrux_impl!(
    libcrux_neon,
    mlkem768,
    MlKem768KeyPair,
    MlKem768Ciphertext,
    "",
    libcrux_ml_kem::mlkem768::neon,
    unpacked = libcrux_ml_kem::mlkem768::neon::unpacked
);
libcrux_impl!(
    libcrux_1024,
    mlkem1024,
    MlKem1024KeyPair,
    MlKem1024Ciphertext,
    "1024-",
    libcrux_ml_kem::mlkem1024
);
libcrux_impl!(
    libcrux_portable_1024,
    mlkem1024,
    MlKem1024KeyPair,
    MlKem1024Ciphertext,
    "1024-",
    libcrux_ml_kem::mlkem1024::portable,
    unpacked = libcrux_ml_kem::mlkem1024::portable::unpacked
);
#[cfg(target_arch = "aarch64")]
libcrux_impl!(
    libcrux_neon_1024,
    mlkem1024,
    MlKem1024KeyPair,
    MlKem1024Ciphertext,
    "1024-",
    libcrux_ml_kem::mlkem1024::neon,
    unpacked = libcrux_ml_kem::mlkem1024::neon::unpacked
);

type Ops = fn(&str) -> Box<dyn FnMut(usize)>;

fn libcrux_any(op: &str, at768: Ops, at1024: Ops) -> Box<dyn FnMut(usize)> {
    if op.starts_with("1024-") {
        at1024(op)
    } else {
        at768(op)
    }
}

fn rustcrypto_1024(op: &str) -> Box<dyn FnMut(usize)> {
    let seeds = seeds(POOL);
    let ms = messages(POOL);
    let dks: Vec<ml_kem_reference::DecapsulationKey1024> = seeds
        .iter()
        .map(|s| ml_kem_reference::DecapsulationKey1024::from_seed((*s).into()))
        .collect();
    let eks: Vec<_> = dks
        .iter()
        .map(|k| k.encapsulation_key().to_bytes())
        .collect();
    let cts: Vec<_> = dks
        .iter()
        .zip(&ms)
        .map(|(k, m)| {
            k.encapsulation_key()
                .encapsulate_deterministic(&(*m).into())
                .0
        })
        .collect();
    match op {
        "1024-keygen" => Box::new(move |i| {
            black_box(ml_kem_reference::DecapsulationKey1024::from_seed(
                black_box(seeds[i]).into(),
            ));
        }),
        "1024-encaps" => Box::new(move |i| {
            let ek = ml_kem_reference::EncapsulationKey1024::new(black_box(&eks[i])).unwrap();
            black_box(ek.encapsulate_deterministic(&black_box(ms[i]).into()));
        }),
        "1024-decaps-cached" => Box::new(move |i| {
            black_box(dks[i].decapsulate(black_box(&cts[i])));
        }),
        _ => panic!("unknown op {op}"),
    }
}

fn rustcrypto(op: &str) -> Box<dyn FnMut(usize)> {
    if op.starts_with("1024-") {
        return rustcrypto_1024(op);
    }
    let seeds = seeds(POOL);
    let ms = messages(POOL);
    let dks: Vec<ml_kem_reference::DecapsulationKey768> = seeds
        .iter()
        .map(|s| ml_kem_reference::DecapsulationKey768::from_seed((*s).into()))
        .collect();
    let eks: Vec<_> = dks
        .iter()
        .map(|k| k.encapsulation_key().to_bytes())
        .collect();
    let cts: Vec<_> = dks
        .iter()
        .zip(&ms)
        .map(|(k, m)| {
            k.encapsulation_key()
                .encapsulate_deterministic(&(*m).into())
                .0
        })
        .collect();
    match op {
        "keygen" => Box::new(move |i| {
            black_box(ml_kem_reference::DecapsulationKey768::from_seed(
                black_box(seeds[i]).into(),
            ));
        }),
        "encaps" => Box::new(move |i| {
            let ek = ml_kem_reference::EncapsulationKey768::new(black_box(&eks[i])).unwrap();
            black_box(ek.encapsulate_deterministic(&black_box(ms[i]).into()));
        }),
        "decaps-cached" => Box::new(move |i| {
            black_box(dks[i].decapsulate(black_box(&cts[i])));
        }),
        _ => panic!("unknown op {op}"),
    }
}

/// aws-lc-rs: its keygen draws its own seed, and its encapsulation its own message.
#[cfg(not(target_arch = "wasm32"))]
fn awslc(op: &str) -> Box<dyn FnMut(usize)> {
    use aws_lc_rs::kem::{Ciphertext, DecapsulationKey, EncapsulationKey, ML_KEM_768};
    let dks: Vec<DecapsulationKey> = (0..POOL)
        .map(|_| DecapsulationKey::generate(&ML_KEM_768).unwrap())
        .collect();
    let eks: Vec<Vec<u8>> = dks
        .iter()
        .map(|k| {
            k.encapsulation_key()
                .unwrap()
                .key_bytes()
                .unwrap()
                .as_ref()
                .to_vec()
        })
        .collect();
    let cts: Vec<Vec<u8>> = dks
        .iter()
        .map(|k| {
            k.encapsulation_key()
                .unwrap()
                .encapsulate()
                .unwrap()
                .0
                .as_ref()
                .to_vec()
        })
        .collect();
    match op {
        "keygen" => Box::new(move |_| {
            black_box(DecapsulationKey::generate(&ML_KEM_768).unwrap());
        }),
        "encaps" => Box::new(move |i| {
            let ek = EncapsulationKey::new(&ML_KEM_768, black_box(&eks[i])).unwrap();
            black_box(ek.encapsulate().unwrap());
        }),
        "decaps-cached" => Box::new(move |i| {
            black_box(
                dks[i]
                    .decapsulate(Ciphertext::from(black_box(&cts[i][..])))
                    .unwrap(),
            );
        }),
        _ => panic!("unknown op {op}"),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, imp, op, iters] = &args[..] else {
        eprintln!("usage: ops IMPL OP ITERS");
        std::process::exit(2);
    };
    let iters: usize = iters.parse().expect("ITERS is a count");
    let mut run = match imp.as_str() {
        "ours" => ours(op),
        "libcrux" => libcrux_any(op, libcrux, libcrux_1024),
        "libcrux-portable" => libcrux_any(op, libcrux_portable, libcrux_portable_1024),
        #[cfg(target_arch = "aarch64")]
        "libcrux-neon" => libcrux_any(op, libcrux_neon, libcrux_neon_1024),
        "rustcrypto" => rustcrypto(op),
        #[cfg(not(target_arch = "wasm32"))]
        "awslc" => awslc(op),
        _ => panic!("unknown impl {imp}"),
    };
    #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
    let start = Instant::now();
    for i in 0..iters {
        run(i % POOL);
    }
    let elapsed = start.elapsed();
    if iters > 0 {
        let per_op = elapsed.as_nanos() / u128::try_from(iters).unwrap();
        println!("wall_ns_per_op {per_op}");
    }
}
