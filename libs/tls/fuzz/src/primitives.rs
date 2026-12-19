#[expect(
    clippy::disallowed_types,
    reason = "the fuzz targets build each fixture once per process"
)]
use std::sync::OnceLock;

use aws_lc_rs::digest;
use aws_lc_rs::kem;
use aws_lc_rs::rsa::KeySize;
use aws_lc_rs::signature::{self, KeyPair};
use tls_client::group::{Ecdh, MlKem};
use tls_client::provider::{EcdhSecret, KemSecret, Provider, RecordKey, TranscriptHash};
use tls_client::suite::{Aead, HashAlg, MAX_HASH_LEN, TAG_LEN};
use tls_client_aws_lc::AwsLc;
use tls_client_floor::Floor;
use x509_verify::signature::{Scheme, Verifier};

pub const MAX_PRIMITIVE_INPUT: usize = 4096;

const FLOOR: Floor = tls_testkit::FLOOR;

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct PrimitiveCounts {
    pub inputs: u64,
    pub ops: [u64; OPS],
    pub both_refused: u64,
}

pub const OPS: usize = 6;
pub const OP_NAMES: [&str; OPS] = ["hash", "hmac", "aead", "ecdh", "ml-kem", "verify"];

struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
    pad: [u8; 32],
}

impl<'a> Reader<'a> {
    fn new(data: &'a [u8]) -> Self {
        let data = &data[..data.len().min(MAX_PRIMITIVE_INPUT)];
        let mut pad = [0u8; 32];
        pad.copy_from_slice(digest::digest(&digest::SHA256, data).as_ref());
        Self { data, pos: 0, pad }
    }

    fn byte(&mut self) -> u8 {
        let b =
            self.data.get(self.pos).copied().unwrap_or(
                self.pad[self.pos % 32] ^ u8::try_from(self.pos / 32 % 256).unwrap_or(0),
            );
        self.pos += 1;
        b
    }

    fn below(&mut self, n: usize) -> usize {
        usize::from(self.byte()) % n
    }

    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.byte()).collect()
    }

    fn len(&mut self, max: usize) -> usize {
        let hi = usize::from(self.byte()) << 8 | usize::from(self.byte());
        if self.byte() & 1 == 0 {
            hi % 64
        } else {
            hi % (max + 1)
        }
    }
}

pub fn check_primitives(data: &[u8], counts: &mut PrimitiveCounts) {
    let mut r = Reader::new(data);
    let op = r.below(OPS);
    counts.inputs += 1;
    counts.ops[op] += 1;
    let refused = match op {
        0 => hash(&mut r),
        1 => hmac(&mut r),
        2 => aead(&mut r),
        3 => ecdh(&mut r),
        4 => ml_kem(&mut r),
        _ => verify(&mut r),
    };
    counts.both_refused += u64::from(refused);
}

fn hash_alg(r: &mut Reader<'_>) -> HashAlg {
    if r.byte() & 1 == 0 {
        HashAlg::Sha256
    } else {
        HashAlg::Sha384
    }
}

fn hash(r: &mut Reader<'_>) -> bool {
    let alg = hash_alg(r);
    let (mut aws, mut first) = (AwsLc.hash(alg), FLOOR.hash(alg));
    for _ in 0..=r.below(4) {
        let part = {
            let n = r.len(1000);
            r.bytes(n)
        };
        aws.update(&part);
        first.update(&part);
        let (mut out_aws, mut out_first) = ([0u8; MAX_HASH_LEN], [0u8; MAX_HASH_LEN]);
        assert_eq!(aws.current(&mut out_aws), first.current(&mut out_first));
        assert_eq!(out_aws, out_first, "transcript hash {alg:?}");
    }
    false
}

fn hmac(r: &mut Reader<'_>) -> bool {
    let alg = hash_alg(r);
    let key = {
        let n = r.len(200);
        r.bytes(n)
    };
    let parts: Vec<Vec<u8>> = (0..r.below(4))
        .map(|_| {
            let n = r.len(500);
            r.bytes(n)
        })
        .collect();
    let refs = core::array::from_fn(|i| parts.get(i).map_or(&[][..], Vec::as_slice));
    let (mut x, mut y) = ([0u8; MAX_HASH_LEN], [0u8; MAX_HASH_LEN]);
    AwsLc.hmac(alg, &key, refs, &mut x);
    FLOOR.hmac(alg, &key, refs, &mut y);
    assert_eq!(x, y, "HMAC {alg:?}");
    false
}

fn aead(r: &mut Reader<'_>) -> bool {
    let alg = [Aead::Aes128Gcm, Aead::Aes256Gcm, Aead::ChaCha20Poly1305][r.below(3)];
    let key = r.bytes(if alg == Aead::Aes128Gcm { 16 } else { 32 });
    let nonce: [u8; 12] = r.bytes(12).try_into().expect("12 octets");
    let aad = {
        let n = r.len(64);
        r.bytes(n)
    };
    let plain = {
        let n = r.len(2000);
        r.bytes(n)
    };
    let (ka, kb) = (
        AwsLc.record_key(alg, &key).expect("aws-lc-rs key"),
        FLOOR.record_key(alg, &key).expect("first-party key"),
    );
    let (mut ca, mut cb) = (plain.clone(), plain.clone());
    let (mut ta, mut tb) = ([0u8; TAG_LEN], [0u8; TAG_LEN]);
    ka.seal(&nonce, &aad, &mut ca, &mut ta).expect("seals");
    kb.seal(&nonce, &aad, &mut cb, &mut tb).expect("seals");
    assert_eq!((&ca, ta), (&cb, tb), "{alg:?} seal");
    let mut sealed = ca;
    sealed.extend_from_slice(&ta);
    let flip = r.below(2) == 1;
    if flip {
        let bit = r.below(sealed.len() * 8);
        sealed[bit / 8] ^= 1 << (bit % 8);
    }
    let (mut oa, mut ob) = (sealed.clone(), sealed);
    let (ra, rb) = (
        ka.open(&nonce, &aad, &mut oa),
        kb.open(&nonce, &aad, &mut ob),
    );
    assert_eq!(ra.is_ok(), rb.is_ok(), "{alg:?} open, changed {flip}");
    assert_eq!(ra.is_ok(), !flip, "{alg:?} open, changed {flip}");
    if ra.is_ok() {
        assert_eq!(oa[..plain.len()], ob[..plain.len()]);
        assert_eq!(oa[..plain.len()], plain[..]);
    }
    ra.is_err()
}

fn ecdh(r: &mut Reader<'_>) -> bool {
    let group = [Ecdh::X25519, Ecdh::P256, Ecdh::P384][r.below(3)];
    let key_len = if group == Ecdh::P384 { 48 } else { 32 };
    let private = r.bytes(key_len);
    let aws = tls_client_aws_lc::EcdhKey::from_private(group, &private);
    let first = tls_client_floor::EcdhKey::from_private(group, &private);
    assert_eq!(aws.is_ok(), first.is_ok(), "{group:?} private key");
    let (Ok(aws), Ok(first)) = (aws, first) else {
        return true;
    };
    let (mut pa, mut pb) = ([0u8; 97], [0u8; 97]);
    let len = aws.public(&mut pa).expect("public");
    assert_eq!(
        len,
        first.public(&mut pb).expect("public"),
        "{group:?} public length"
    );
    assert_eq!(pa[..len], pb[..len], "{group:?} public value");
    let mut peer = match r.below(3) {
        0 | 1 => {
            let other = r.bytes(key_len);
            let Ok(other_key) = tls_client_aws_lc::EcdhKey::from_private(group, &other) else {
                return true;
            };
            let mut p = [0u8; 97];
            let other_len = other_key.public(&mut p).expect("public");
            p[..other_len].to_vec()
        }
        _ => {
            let other_len = (len + r.below(3)).saturating_sub(1);
            r.bytes(other_len)
        }
    };
    if r.below(2) == 1 && !peer.is_empty() {
        let i = r.below(peer.len());
        peer[i] ^= 1 << r.below(8);
    }
    let (mut za, mut zb) = ([0u8; 48], [0u8; 48]);
    let (ra, rb) = (aws.agree(&peer, &mut za), first.agree(&peer, &mut zb));
    assert_eq!(ra, rb, "{group:?} agreement on {peer:02x?}");
    assert_eq!(za, zb, "{group:?} shared secret");
    ra.is_err()
}

fn ml_kem(r: &mut Reader<'_>) -> bool {
    let params = if r.byte() & 1 == 0 {
        MlKem::MlKem768
    } else {
        MlKem::MlKem1024
    };
    let seed: [u8; 64] = r.bytes(64).try_into().expect("64 octets");
    let (dk, ek) = match params {
        MlKem::MlKem768 => {
            let k = ml_kem::mlkem768::DecapsulationKey::from_seed(&seed);
            (
                k.to_bytes().to_vec(),
                k.encapsulation_key().as_bytes().to_vec(),
            )
        }
        MlKem::MlKem1024 => {
            let k = ml_kem::mlkem1024::DecapsulationKey::from_seed(&seed);
            (
                k.to_bytes().to_vec(),
                k.encapsulation_key().as_bytes().to_vec(),
            )
        }
    };
    let alg = match params {
        MlKem::MlKem768 => &kem::ML_KEM_768,
        MlKem::MlKem1024 => &kem::ML_KEM_1024,
    };
    let (ct, expected) = if r.below(4) == 0 {
        (r.bytes(params.ct_len()), None)
    } else {
        let e = kem::EncapsulationKey::new(alg, &ek).expect("aws-lc-rs takes the key");
        let (ct, ss) = e.encapsulate().expect("encapsulates");
        let mut ct = ct.as_ref().to_vec();
        let changed = r.below(2) == 1;
        if changed {
            let i = r.below(ct.len());
            ct[i] ^= 1 << r.below(8);
        }
        (ct, (!changed).then(|| ss.as_ref().to_vec()))
    };
    let a = tls_client_aws_lc::KemKey::from_bytes(params, &dk).expect("aws-lc-rs key");
    let b = tls_client_floor::KemKey::from_bytes(params, &dk).expect("first-party key");
    let (mut sa, mut sb) = ([0u8; 32], [0u8; 32]);
    a.decapsulate(&ct, &mut sa).expect("decapsulates");
    b.decapsulate(&ct, &mut sb).expect("decapsulates");
    assert_eq!(sa, sb, "{params:?} shared secret");
    let refused = expected.is_none();
    if let Some(ss) = expected {
        assert_eq!(sa[..], ss[..], "{params:?} encapsulated secret");
    }
    refused
}

type Sign = Box<dyn Fn(&[u8]) -> Vec<u8> + Send + Sync>;

struct Signer {
    scheme: Scheme,
    public: Vec<u8>,
    sign: Sign,
}

fn ecdsa_signer(scheme: Scheme, alg: &'static signature::EcdsaSigningAlgorithm) -> Signer {
    let k = signature::EcdsaKeyPair::generate(alg).expect("ECDSA key");
    let public = k.public_key().as_ref().to_vec();
    Signer {
        scheme,
        public,
        sign: Box::new(move |m| {
            let rng = aws_lc_rs::rand::SystemRandom::new();
            k.sign(&rng, m).expect("signs").as_ref().to_vec()
        }),
    }
}

fn rsa_signer(scheme: Scheme, k: &'static signature::RsaKeyPair) -> Signer {
    use signature::{
        RSA_PKCS1_SHA256, RSA_PKCS1_SHA384, RSA_PKCS1_SHA512, RSA_PSS_SHA256, RSA_PSS_SHA384,
        RSA_PSS_SHA512,
    };
    let enc: &'static dyn signature::RsaEncoding = match scheme {
        Scheme::RsaPkcs1Sha256 => &RSA_PKCS1_SHA256,
        Scheme::RsaPkcs1Sha384 => &RSA_PKCS1_SHA384,
        Scheme::RsaPkcs1Sha512 => &RSA_PKCS1_SHA512,
        Scheme::RsaPssSha256 => &RSA_PSS_SHA256,
        Scheme::RsaPssSha384 => &RSA_PSS_SHA384,
        _ => &RSA_PSS_SHA512,
    };
    Signer {
        scheme,
        public: k.public_key().as_ref().to_vec(),
        sign: Box::new(move |m| {
            let rng = aws_lc_rs::rand::SystemRandom::new();
            let mut sig = vec![0; k.public_modulus_len()];
            k.sign(enc, &rng, m, &mut sig).expect("signs");
            sig
        }),
    }
}

fn ml_dsa_signer(scheme: Scheme, alg: &'static signature::PqdsaSigningAlgorithm) -> Signer {
    let k = signature::PqdsaKeyPair::generate(alg).expect("ML-DSA key");
    Signer {
        scheme,
        public: k.public_key().as_ref().to_vec(),
        sign: Box::new(move |m| {
            let mut sig = vec![0; alg.signature_len()];
            let n = k.sign(m, &mut sig).expect("signs");
            sig.truncate(n);
            sig
        }),
    }
}

fn signers() -> &'static [Signer] {
    #[expect(
        clippy::disallowed_types,
        reason = "the fuzz targets build each fixture once per process"
    )]
    static SIGNERS: OnceLock<Vec<Signer>> = OnceLock::new();
    #[expect(
        clippy::disallowed_types,
        reason = "the fuzz targets build each fixture once per process"
    )]
    static RSA: OnceLock<signature::RsaKeyPair> = OnceLock::new();
    SIGNERS.get_or_init(|| {
        use signature::{
            ECDSA_P256_SHA256_ASN1_SIGNING as P256_256, ECDSA_P384_SHA384_ASN1_SIGNING as P384_384,
        };
        let rsa =
            RSA.get_or_init(|| signature::RsaKeyPair::generate(KeySize::Rsa2048).expect("RSA key"));
        let ed = signature::Ed25519KeyPair::generate().expect("Ed25519 key");
        let ed_public = ed.public_key().as_ref().to_vec();
        let mut s = vec![
            Signer {
                scheme: Scheme::Ed25519,
                public: ed_public,
                sign: Box::new(move |m| ed.sign(m).as_ref().to_vec()),
            },
            ecdsa_signer(Scheme::EcdsaP256Sha256, &P256_256),
            ecdsa_signer(Scheme::EcdsaP384Sha384, &P384_384),
        ];
        for scheme in [
            Scheme::RsaPkcs1Sha256,
            Scheme::RsaPkcs1Sha384,
            Scheme::RsaPkcs1Sha512,
            Scheme::RsaPssSha256,
            Scheme::RsaPssSha384,
            Scheme::RsaPssSha512,
        ] {
            s.push(rsa_signer(scheme, rsa));
        }
        s.push(ml_dsa_signer(
            Scheme::MlDsa44,
            &signature::ML_DSA_44_SIGNING,
        ));
        s.push(ml_dsa_signer(
            Scheme::MlDsa65,
            &signature::ML_DSA_65_SIGNING,
        ));
        s.push(ml_dsa_signer(
            Scheme::MlDsa87,
            &signature::ML_DSA_87_SIGNING,
        ));
        s
    })
}

fn verify(r: &mut Reader<'_>) -> bool {
    let all = signers();
    let s = &all[r.below(all.len())];
    let message = {
        let n = r.len(300);
        r.bytes(n)
    };
    let mut sig = (s.sign)(&message);
    let mut msg = message;
    let change = r.below(5);
    match change {
        0 | 1 => {}
        2 if !sig.is_empty() => {
            let i = r.below(sig.len());
            sig[i] ^= 1 << r.below(8);
        }
        3 if !msg.is_empty() => {
            let i = r.below(msg.len());
            msg[i] ^= 1 << r.below(8);
        }
        _ => {
            let cut = r.below(sig.len() + 1);
            sig.truncate(cut);
            if r.byte() & 1 == 1 {
                sig.push(r.byte());
            }
        }
    }
    let a = AwsLc.verify(s.scheme, &s.public, &msg, &sig);
    let b = FLOOR.verify(s.scheme, &s.public, &msg, &sig);
    assert_eq!(
        a, b,
        "{:?} on change {change}: aws-lc-rs {a}, first-party {b}",
        s.scheme
    );
    if change <= 1 {
        assert!(a, "{:?}: an unchanged signature verifies", s.scheme);
    }
    !a
}
