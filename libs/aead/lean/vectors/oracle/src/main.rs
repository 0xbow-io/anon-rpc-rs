use aes_gcm::aead::array::Array;
use aes_gcm::aead::consts::{U1, U11, U12, U128, U13, U14, U15, U16, U17, U32, U4, U64, U8};
use aes_gcm::aead::{Aead, AeadCore, KeyInit, Payload};
use aes_gcm::aes::{Aes128, Aes256};
use aes_gcm::AesGcm;
use chacha20::cipher::{KeyIvInit, StreamCipher, StreamCipherCore, StreamCipherSeek};
use chacha20poly1305::ChaCha20Poly1305;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

fn hex(b: &[u8]) -> String {
    ct_hex::encode(b, ct_hex::Case::Lower)
}

#[derive(Clone, Copy, PartialEq)]
enum Alg {
    ChaCha,
    Aes128,
    Aes256,
}

impl Alg {
    fn name(self) -> &'static str {
        match self {
            Alg::ChaCha => "chacha20-poly1305",
            Alg::Aes128 => "aes-128-gcm",
            Alg::Aes256 => "aes-256-gcm",
        }
    }
    fn key_len(self) -> usize {
        if self == Alg::Aes128 {
            16
        } else {
            32
        }
    }
    fn ring(self) -> &'static ring::aead::Algorithm {
        match self {
            Alg::ChaCha => &ring::aead::CHACHA20_POLY1305,
            Alg::Aes128 => &ring::aead::AES_128_GCM,
            Alg::Aes256 => &ring::aead::AES_256_GCM,
        }
    }
}

fn rc_seal<C: Aead + KeyInit>(key: &[u8], nonce: &[u8], aad: &[u8], pt: &[u8]) -> Vec<u8> {
    let c = C::new_from_slice(key).unwrap();
    let n = Array::try_from(nonce).unwrap();
    c.encrypt(&n, Payload { msg: pt, aad }).unwrap()
}

fn rc_open<C: Aead + KeyInit>(key: &[u8], nonce: &[u8], aad: &[u8], ct: &[u8]) -> Option<Vec<u8>> {
    let c = C::new_from_slice(key).unwrap();
    let n = Array::try_from(nonce).unwrap();
    c.decrypt(&n, Payload { msg: ct, aad }).ok()
}

fn seal(alg: Alg, key: &[u8], nonce: &[u8], aad: &[u8], pt: &[u8]) -> Vec<u8> {
    let rc = match alg {
        Alg::ChaCha => rc_seal::<ChaCha20Poly1305>(key, nonce, aad, pt),
        Alg::Aes128 => rc_seal::<AesGcm<Aes128, U12>>(key, nonce, aad, pt),
        Alg::Aes256 => rc_seal::<AesGcm<Aes256, U12>>(key, nonce, aad, pt),
    };
    let k = ring::aead::LessSafeKey::new(ring::aead::UnboundKey::new(alg.ring(), key).unwrap());
    let mut buf = pt.to_vec();
    let n = ring::aead::Nonce::try_assume_unique_for_key(nonce).unwrap();
    k.seal_in_place_append_tag(n, ring::aead::Aad::from(aad), &mut buf)
        .unwrap();
    assert_eq!(
        rc,
        buf,
        "RustCrypto and ring disagree on {} sealing",
        alg.name()
    );
    rc
}

fn open(alg: Alg, key: &[u8], nonce: &[u8], aad: &[u8], ct: &[u8]) -> Option<Vec<u8>> {
    let rc = match alg {
        Alg::ChaCha => rc_open::<ChaCha20Poly1305>(key, nonce, aad, ct),
        Alg::Aes128 => rc_open::<AesGcm<Aes128, U12>>(key, nonce, aad, ct),
        Alg::Aes256 => rc_open::<AesGcm<Aes256, U12>>(key, nonce, aad, ct),
    };
    let k = ring::aead::LessSafeKey::new(ring::aead::UnboundKey::new(alg.ring(), key).unwrap());
    let mut buf = ct.to_vec();
    let r = ring::aead::Nonce::try_assume_unique_for_key(nonce)
        .ok()
        .and_then(|n| {
            k.open_in_place(n, ring::aead::Aad::from(aad), &mut buf)
                .ok()
                .map(|p| p.to_vec())
        });
    assert_eq!(
        rc,
        r,
        "RustCrypto and ring disagree on {} opening",
        alg.name()
    );
    rc
}

const PT_LENS: [usize; 24] = [
    0, 1, 15, 16, 17, 31, 32, 33, 47, 48, 49, 63, 64, 65, 127, 128, 129, 191, 192, 193, 255, 256,
    257, 1024,
];
const AAD_LENS: [usize; 11] = [0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65];

fn aead_lines(out: &mut Vec<String>, rng: &mut Rng) {
    for alg in [Alg::ChaCha, Alg::Aes128, Alg::Aes256] {
        out.push(format!(
            "# {}: plaintext and associated-data lengths",
            alg.name()
        ));
        let mut cases: Vec<(usize, usize)> = PT_LENS.iter().map(|&p| (p, 13)).collect();
        for pt in [0, 37] {
            cases.extend(AAD_LENS.iter().map(|&a| (pt, a)));
        }
        for (plen, alen) in cases {
            let key = rng.bytes(alg.key_len());
            let nonce = rng.bytes(12);
            let aad = rng.bytes(alen);
            let pt = rng.bytes(plen);
            let ct = seal(alg, &key, &nonce, &aad, &pt);
            assert_eq!(open(alg, &key, &nonce, &aad, &ct).as_deref(), Some(&pt[..]));
            out.push(format!(
                "aead-seal alg={} key={} nonce={} aad={} pt={} out={}",
                alg.name(),
                hex(&key),
                hex(&nonce),
                hex(&aad),
                hex(&pt),
                hex(&ct)
            ));
            out.push(format!(
                "aead-open alg={} key={} nonce={} aad={} ct={} pt={}",
                alg.name(),
                hex(&key),
                hex(&nonce),
                hex(&aad),
                hex(&ct),
                hex(&pt)
            ));
        }
        out.push(format!(
            "# {}: one bit changed in each input of a decryption, or an octet dropped",
            alg.name()
        ));
        let key = rng.bytes(alg.key_len());
        let nonce = rng.bytes(12);
        let aad = rng.bytes(13);
        let pt = rng.bytes(33);
        let ct = seal(alg, &key, &nonce, &aad, &pt);
        let flip = |b: &[u8], i: usize, bit: u8| {
            let mut v = b.to_vec();
            v[i] ^= 1 << bit;
            v
        };
        let last = ct.len() - 1;
        type KeyNonceAadCiphertext = (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>);
        let changed: Vec<KeyNonceAadCiphertext> = vec![
            (key.clone(), nonce.clone(), aad.clone(), flip(&ct, 0, 0)),
            (key.clone(), nonce.clone(), aad.clone(), flip(&ct, 32, 7)),
            (key.clone(), nonce.clone(), aad.clone(), flip(&ct, 33, 0)),
            (key.clone(), nonce.clone(), aad.clone(), flip(&ct, last, 7)),
            (key.clone(), nonce.clone(), flip(&aad, 0, 0), ct.clone()),
            (key.clone(), nonce.clone(), flip(&aad, 12, 7), ct.clone()),
            (key.clone(), flip(&nonce, 0, 0), aad.clone(), ct.clone()),
            (key.clone(), flip(&nonce, 11, 7), aad.clone(), ct.clone()),
            (flip(&key, 0, 0), nonce.clone(), aad.clone(), ct.clone()),
            (key.clone(), nonce.clone(), aad.clone(), ct[..last].to_vec()),
            (
                key.clone(),
                nonce.clone(),
                aad.clone(),
                [&ct[..], &[0]].concat(),
            ),
            (key.clone(), nonce.clone(), aad.clone(), Vec::new()),
        ];
        for (k, n, a, c) in changed {
            assert_eq!(open(alg, &k, &n, &a, &c), None);
            out.push(format!(
                "aead-open alg={} key={} nonce={} aad={} ct={} pt=error",
                alg.name(),
                hex(&k),
                hex(&n),
                hex(&a),
                hex(&c)
            ));
        }
    }
}

fn gcm_with<N, T>(key: &[u8], nonce: &[u8], aad: &[u8], pt: &[u8]) -> (Vec<u8>, Vec<u8>)
where
    N: aes_gcm::aead::array::ArraySize,
    T: aes_gcm::TagSize,
    AesGcm<Aes128, N, T>: Aead + KeyInit + AeadCore,
{
    let out = rc_seal::<AesGcm<Aes128, N, T>>(key, nonce, aad, pt);
    let (c, t) = out.split_at(pt.len());
    assert_eq!(
        rc_open::<AesGcm<Aes128, N, T>>(key, nonce, aad, &out).as_deref(),
        Some(pt)
    );
    (c.to_vec(), t.to_vec())
}

fn gcm_lines(out: &mut Vec<String>, rng: &mut Rng) {
    out.push(
        "# AES-128-GCM with IVs of other lengths (SP 800-38D section 7.1 step 2's GHASH path)"
            .into(),
    );
    let emit = |out: &mut Vec<String>,
                key: &[u8],
                iv: &[u8],
                aad: &[u8],
                pt: &[u8],
                ct: Vec<u8>,
                tag: Vec<u8>| {
        let t = 8 * tag.len();
        out.push(format!(
            "gcm-ae key={} iv={} aad={} pt={} t={t} ct={} tag={}",
            hex(key),
            hex(iv),
            hex(aad),
            hex(pt),
            hex(&ct),
            hex(&tag)
        ));
        out.push(format!(
            "gcm-ad key={} iv={} aad={} ct={} tag={} t={t} pt={}",
            hex(key),
            hex(iv),
            hex(aad),
            hex(&ct),
            hex(&tag),
            hex(pt)
        ));
    };
    macro_rules! iv_case {
        ($n:ty, $len:expr) => {{
            let key = rng.bytes(16);
            let iv = rng.bytes($len);
            let aad = rng.bytes(20);
            let pt = rng.bytes(40);
            let (c, t) = gcm_with::<$n, U16>(&key, &iv, &aad, &pt);
            emit(out, &key, &iv, &aad, &pt, c, t);
        }};
    }
    iv_case!(U1, 1);
    iv_case!(U8, 8);
    iv_case!(U11, 11);
    iv_case!(U13, 13);
    iv_case!(U16, 16);
    iv_case!(U17, 17);
    iv_case!(U32, 32);
    iv_case!(U64, 64);
    iv_case!(U128, 128);
    out.push(
        "# AES-128-GCM with the tag lengths of SP 800-38D section 5.2.1.2 below 128 bits".into(),
    );
    macro_rules! tag_case {
        ($t:ty) => {{
            let key = rng.bytes(16);
            let iv = rng.bytes(12);
            let aad = rng.bytes(17);
            let pt = rng.bytes(33);
            let (c, t) = gcm_with::<U12, $t>(&key, &iv, &aad, &pt);
            emit(out, &key, &iv, &aad, &pt, c, t);
        }};
    }
    tag_case!(U15);
    tag_case!(U14);
    tag_case!(U13);
    tag_case!(U12);
    tag_case!(U8);
    tag_case!(U4);
}

fn chacha_core(key: &[u8], counter: u32, nonce: &[u8], pt: &[u8]) -> Vec<u8> {
    let mut core = chacha20::ChaChaCore::<chacha20::R20, chacha20::variants::Ietf>::new(
        key.try_into().unwrap(),
        nonce.try_into().unwrap(),
    );
    let mut out = Vec::with_capacity(pt.len());
    for (i, chunk) in pt.chunks(64).enumerate() {
        core.set_block_pos(counter.checked_add(i as u32).unwrap());
        let mut block = Default::default();
        core.write_keystream_block(&mut block);
        out.extend(chunk.iter().zip(block.iter()).map(|(p, k)| p ^ k));
    }
    out
}

fn chacha_lines(out: &mut Vec<String>, rng: &mut Rng) {
    out.push("# ChaCha20 at the top of the 32-bit block counter, up to block 2^32 - 1".into());
    for (counter, len) in [
        (0xffff_ffffu32, 64usize),
        (0xffff_ffff, 1),
        (0xffff_fffe, 128),
        (0xffff_fffe, 65),
        (0xffff_fffe, 64),
        (0xffff_fffd, 100),
    ] {
        let key = rng.bytes(32);
        let nonce = rng.bytes(12);
        let pt = rng.bytes(len);
        let ct = chacha_core(&key, counter, &nonce, &pt);
        let mut c = chacha20::ChaCha20::new(
            key.as_slice().try_into().unwrap(),
            nonce.as_slice().try_into().unwrap(),
        );
        c.try_seek(64 * counter as u64).unwrap();
        let mut wrapped = pt.clone();
        match c.try_apply_keystream(&mut wrapped) {
            Ok(()) => assert_eq!(wrapped, ct),
            Err(_) => assert!(counter as u64 + len.div_ceil(64) as u64 == 1 << 32),
        }
        out.push(format!(
            "chacha20 key={} counter={counter} nonce={} pt={} ct={}",
            hex(&key),
            hex(&nonce),
            hex(&pt),
            hex(&ct)
        ));
    }
}

fn poly_lines(out: &mut Vec<String>, rng: &mut Rng) {
    out.push(
        "# Poly1305: r of zero, one and every clamped bit set, s of zero and 2^128 - 1, messages"
            .into(),
    );
    out.push("# of all-ones and all-zero octets across the block boundary".into());
    let rs: [[u8; 16]; 3] = [
        [0; 16],
        {
            let mut r = [0u8; 16];
            r[0] = 1;
            r
        },
        [0xff; 16],
    ];
    for r in rs {
        for s in [[0u8; 16], [0xff; 16]] {
            for msg in [
                vec![],
                vec![0xff],
                vec![0xff; 15],
                vec![0xff; 16],
                vec![0xff; 17],
                vec![0xff; 32],
                vec![0xff; 64],
                vec![0; 16],
                rng.bytes(100),
            ] {
                let key: Vec<u8> = [&r[..], &s[..]].concat();
                let tag = poly1305::Poly1305::new(key.as_slice().try_into().unwrap())
                    .compute_unpadded(&msg);
                out.push(format!(
                    "poly1305 key={} msg={} tag={}",
                    hex(&key),
                    hex(&msg),
                    hex(&tag)
                ));
            }
        }
    }
}

fn main() {
    let dir = std::env::args()
        .nth(1)
        .unwrap_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/..").into());
    let mut rng = Rng(0x0aead);
    let mut out = vec![
        "# Boundary vectors from the standalone crate in ./oracle (src/main.rs says what each part".into(),
        "# covers): RustCrypto aes-gcm 0.11.1, chacha20poly1305 0.11.0, chacha20 0.10.2 and".into(),
        "# poly1305 0.9.1, and ring 0.17.14, which agrees on every ChaCha20-Poly1305 and 12-octet".into(),
        "# nonce AES-GCM line; generate.py checks the GCM IV and tag lines against Go, the ChaCha20".into(),
        "# lines against OpenSSL 3 and the Poly1305 lines against its own arithmetic.".into(),
    ];
    aead_lines(&mut out, &mut rng);
    gcm_lines(&mut out, &mut rng);
    chacha_lines(&mut out, &mut rng);
    poly_lines(&mut out, &mut rng);
    let body: String = out.iter().map(|l| format!("{l}\n")).collect();
    std::fs::write(format!("{dir}/oracle.txt"), body).unwrap();
    println!(
        "oracle.txt: {} lines",
        out.iter().filter(|l| !l.starts_with('#')).count()
    );
}
