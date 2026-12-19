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
        op if op.starts_with("xwing-") => xwing_ours(op),
        op if op.starts_with("1024-") => mlkem1024_ours(op),
        op if op.starts_with("hybrid-") => hybrid_ours(op),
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

fn xwing_ours(op: &str) -> Box<dyn FnMut(usize)> {
    use xwing_mlkem::xwing;
    let seeds: Vec<[u8; 32]> = seeds(POOL)
        .iter()
        .map(|s| *s.first_chunk().unwrap())
        .collect();
    let eseeds = seeds_64(POOL);
    let dks: Vec<xwing::DecapsulationKey> = seeds
        .iter()
        .map(xwing::DecapsulationKey::from_seed)
        .collect();
    let eks: Vec<_> = dks
        .iter()
        .map(xwing::DecapsulationKey::encapsulation_key_bytes)
        .collect();
    let cts: Vec<xwing::Ciphertext> = dks
        .iter()
        .zip(&eseeds)
        .map(|(k, e)| k.encapsulation_key().encapsulate_derand(e).0)
        .collect();
    match op {
        "xwing-keygen" => Box::new(move |i| {
            black_box(xwing::DecapsulationKey::from_seed(black_box(&seeds[i])));
        }),
        "xwing-encaps" => Box::new(move |i| {
            let ek = xwing::EncapsulationKey::from_bytes(black_box(&eks[i])).unwrap();
            black_box(ek.encapsulate_derand(black_box(&eseeds[i])));
        }),
        "xwing-decaps" => Box::new(move |i| {
            let dk = xwing::DecapsulationKey::from_seed(black_box(&seeds[i]));
            black_box(dk.decapsulate(black_box(&cts[i])));
        }),
        "xwing-decaps-cached" => Box::new(move |i| {
            black_box(dks[i].decapsulate(black_box(&cts[i])));
        }),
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

fn hybrid_seeds(n: usize) -> Vec<[u8; 32]> {
    seeds(n).iter().map(|s| *s.first_chunk().unwrap()).collect()
}

fn hybrid_randomness(n: usize) -> Vec<[u8; 80]> {
    (0..n)
        .map(|i| {
            let mut r: [u8; 80] =
                core::array::from_fn(|j| u8::try_from((i * 37 + j * 11 + 3) % 249).unwrap());
            r[32] &= 0x7f;
            r
        })
        .collect()
}

fn hybrid_ours(op: &str) -> Box<dyn FnMut(usize)> {
    use xwing_mlkem::mlkem1024_p384 as h;
    let seeds = hybrid_seeds(POOL);
    let randomness = hybrid_randomness(POOL);
    let dks: Vec<h::DecapsulationKey> = seeds
        .iter()
        .map(|s| h::DecapsulationKey::from_seed(s).unwrap())
        .collect();
    let eks: Vec<_> = dks
        .iter()
        .map(h::DecapsulationKey::encapsulation_key_bytes)
        .collect();
    let cts: Vec<h::Ciphertext> = dks
        .iter()
        .zip(&randomness)
        .map(|(d, r)| d.encapsulation_key().encapsulate_derand(r).unwrap().0)
        .collect();
    match op {
        "hybrid-keygen" => Box::new(move |i| {
            let dk = h::DecapsulationKey::from_seed(black_box(&seeds[i])).unwrap();
            black_box(dk.encapsulation_key_bytes());
        }),
        "hybrid-encaps" => Box::new(move |i| {
            let ek = h::EncapsulationKey::from_bytes(black_box(&eks[i])).unwrap();
            black_box(ek.encapsulate_derand(black_box(&randomness[i])).unwrap());
        }),
        "hybrid-decaps" => Box::new(move |i| {
            let dk = h::DecapsulationKey::from_seed(black_box(&seeds[i])).unwrap();
            black_box(dk.decapsulate(black_box(&cts[i])).unwrap());
        }),
        "hybrid-decaps-cached" => Box::new(move |i| {
            black_box(dks[i].decapsulate(black_box(&cts[i])).unwrap());
        }),
        "hybrid-decaps-cached-x16" => {
            let randomness = hybrid_randomness(16);
            let batches: Vec<Box<[h::Ciphertext; 16]>> = dks
                .iter()
                .map(|d| {
                    let ek = d.encapsulation_key();
                    Box::new(core::array::from_fn(|j| {
                        ek.encapsulate_derand(&randomness[j]).unwrap().0
                    }))
                })
                .collect();
            Box::new(move |i| {
                let _ = black_box(dks[i].decapsulate_batch(black_box(&*batches[i])));
            })
        }
        _ => panic!("unknown op {op}"),
    }
}

mod composition {
    use libcrux_ml_kem::mlkem1024::{
        MlKem1024Ciphertext, MlKem1024KeyPair, MlKem1024PublicKey, decapsulate, encapsulate,
        generate_key_pair, validate_public_key,
    };
    use p384::elliptic_curve::PrimeField as _;
    use p384::elliptic_curve::point::AffineCoordinates as _;
    use p384::elliptic_curve::sec1::ToEncodedPoint as _;
    use sha3::Digest;
    use shake::{ExtendableOutput as _, Update as _, XofReader as _};

    pub struct DecapsulationKey {
        pq: MlKem1024KeyPair,
        dk_t: p384::NonZeroScalar,
        ek_t: [u8; 97],
    }

    pub struct EncapsulationKey {
        pq: MlKem1024PublicKey,
        ek_t: p384::PublicKey,
        ek_t_bytes: [u8; 97],
    }

    fn scalar(bytes: &[u8]) -> p384::NonZeroScalar {
        let repr: [u8; 48] = bytes.try_into().unwrap();
        let k: Option<p384::Scalar> = p384::Scalar::from_repr(repr.into()).into();
        Option::from(p384::NonZeroScalar::new(k.unwrap())).unwrap()
    }

    fn encode(point: &p384::AffinePoint) -> [u8; 97] {
        point.to_encoded_point(false).as_bytes().try_into().unwrap()
    }

    fn shared_x(scalar: &p384::NonZeroScalar, point: &p384::PublicKey) -> [u8; 48] {
        (point.to_projective() * **scalar).to_affine().x().into()
    }

    fn combiner(ss_pq: &[u8], ss_t: &[u8], ct_t: &[u8], ek_t: &[u8]) -> [u8; 32] {
        let mut kdf = sha3::Sha3_256::new();
        for part in [ss_pq, ss_t, ct_t, ek_t, b"MLKEM1024-P384".as_slice()] {
            Digest::update(&mut kdf, part);
        }
        kdf.finalize().into()
    }

    pub fn from_seed(seed: &[u8; 32]) -> DecapsulationKey {
        let mut expanded = [0u8; 112];
        let mut prg = shake::Shake256::default();
        prg.update(seed);
        prg.finalize_xof().read(&mut expanded);
        let pq = generate_key_pair(expanded[..64].try_into().unwrap());
        let dk_t = scalar(&expanded[64..]);
        let ek_t = encode(
            &p384::PublicKey::from_secret_scalar(&dk_t)
                .as_affine()
                .clone(),
        );
        DecapsulationKey { pq, dk_t, ek_t }
    }

    impl DecapsulationKey {
        pub fn encapsulation_key_bytes(&self) -> Vec<u8> {
            [self.pq.public_key().as_slice(), self.ek_t.as_slice()].concat()
        }

        pub fn decapsulate(&self, ct: &[u8]) -> [u8; 32] {
            let ct_pq: [u8; 1568] = ct[..1568].try_into().unwrap();
            let ss_pq = decapsulate(self.pq.private_key(), &MlKem1024Ciphertext::from(ct_pq));
            let ct_t = p384::PublicKey::from_sec1_bytes(&ct[1568..]).unwrap();
            let ss_t = shared_x(&self.dk_t, &ct_t);
            combiner(&ss_pq, &ss_t, &ct[1568..], &self.ek_t)
        }
    }

    pub fn encapsulation_key(bytes: &[u8]) -> EncapsulationKey {
        let pk: [u8; 1568] = bytes[..1568].try_into().unwrap();
        let pq = MlKem1024PublicKey::from(pk);
        assert!(validate_public_key(&pq));
        let ek_t = p384::PublicKey::from_sec1_bytes(&bytes[1568..]).unwrap();
        EncapsulationKey {
            pq,
            ek_t,
            ek_t_bytes: bytes[1568..].try_into().unwrap(),
        }
    }

    impl EncapsulationKey {
        pub fn encapsulate(&self, randomness: &[u8; 80]) -> (Vec<u8>, [u8; 32]) {
            let (ct_pq, ss_pq) = encapsulate(&self.pq, randomness[..32].try_into().unwrap());
            let sk_e = scalar(&randomness[32..]);
            let ct_t = encode(
                &p384::PublicKey::from_secret_scalar(&sk_e)
                    .as_affine()
                    .clone(),
            );
            let ss_t = shared_x(&sk_e, &self.ek_t);
            let ss = combiner(&ss_pq, &ss_t, &ct_t, &self.ek_t_bytes);
            ([ct_pq.as_slice(), ct_t.as_slice()].concat(), ss)
        }
    }
}

fn hybrid_composition(op: &str) -> Box<dyn FnMut(usize)> {
    let seeds = hybrid_seeds(POOL);
    let randomness = hybrid_randomness(POOL);
    let dks: Vec<_> = seeds.iter().map(composition::from_seed).collect();
    let eks: Vec<_> = dks
        .iter()
        .map(composition::DecapsulationKey::encapsulation_key_bytes)
        .collect();
    let cts: Vec<_> = eks
        .iter()
        .zip(&randomness)
        .map(|(ek, r)| composition::encapsulation_key(ek).encapsulate(r).0)
        .collect();
    match op {
        "hybrid-keygen" => Box::new(move |i| {
            let dk = composition::from_seed(black_box(&seeds[i]));
            black_box(dk.encapsulation_key_bytes());
        }),
        "hybrid-encaps" => Box::new(move |i| {
            let ek = composition::encapsulation_key(black_box(&eks[i]));
            black_box(ek.encapsulate(black_box(&randomness[i])));
        }),
        "hybrid-decaps" => Box::new(move |i| {
            let dk = composition::from_seed(black_box(&seeds[i]));
            black_box(dk.decapsulate(black_box(&cts[i])));
        }),
        "hybrid-decaps-cached" => Box::new(move |i| {
            black_box(dks[i].decapsulate(black_box(&cts[i])));
        }),
        _ => panic!("unknown op {op}"),
    }
}

fn seeds_64(n: usize) -> Vec<[u8; 64]> {
    seeds(n)
        .iter()
        .map(|s| core::array::from_fn(|j| s[j] ^ 0x5a))
        .collect()
}

fn xwing_rustcrypto(op: &str) -> Box<dyn FnMut(usize)> {
    use x_wing::{Decapsulate, Decapsulator, KeyExport};
    let seeds: Vec<[u8; 32]> = seeds(POOL)
        .iter()
        .map(|s| *s.first_chunk().unwrap())
        .collect();
    let eseeds = seeds_64(POOL);
    let dks: Vec<x_wing::DecapsulationKey> = seeds
        .iter()
        .map(|s| x_wing::DecapsulationKey::from(*s))
        .collect();
    let eks: Vec<_> = dks
        .iter()
        .map(|k| k.encapsulation_key().to_bytes())
        .collect();
    let cts: Vec<_> = dks
        .iter()
        .zip(&eseeds)
        .map(|(k, e)| {
            k.encapsulation_key()
                .encapsulate_deterministic(&(*e).into())
                .0
        })
        .collect();
    match op {
        "xwing-keygen" => Box::new(move |i| {
            let dk = x_wing::DecapsulationKey::from(black_box(seeds[i]));
            black_box(dk.encapsulation_key().to_bytes());
        }),
        "xwing-encaps" => Box::new(move |i| {
            let ek = x_wing::EncapsulationKey::try_from(black_box(&eks[i][..])).unwrap();
            black_box(ek.encapsulate_deterministic(&black_box(eseeds[i]).into()));
        }),
        "xwing-decaps" => Box::new(move |i| {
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
    if op.starts_with("xwing-") {
        return xwing_rustcrypto(op);
    }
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
        "composition" => hybrid_composition(op),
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
