use std::fmt::Write as _;
use std::io::Write as _;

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
    fn arr32(&mut self) -> [u8; 32] {
        self.bytes(32).try_into().unwrap()
    }
}

fn hex(b: &[u8]) -> String {
    if b.is_empty() {
        return "-".into();
    }
    ct_hex::encode(b, ct_hex::Case::Lower)
}

fn sha3(b: &[u8]) -> String {
    use sha3::Digest;
    hex(&sha3::Sha3_256::digest(b))
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Pure,
    Sha256,
    Sha512,
    Shake128,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Pure => "pure",
            Kind::Sha256 => "sha256",
            Kind::Sha512 => "sha512",
            Kind::Shake128 => "shake128",
        }
    }
    fn digest(self, m: &[u8]) -> String {
        use sha2::Digest;
        match self {
            Kind::Sha256 => hex(&sha2::Sha256::digest(m)),
            Kind::Sha512 => hex(&sha2::Sha512::digest(m)),
            _ => "-".into(),
        }
    }
    fn pre_hash(self, m: &[u8]) -> (Vec<u8>, [u8; 11]) {
        use fips204::pre_hash as oid;
        use sha2::Digest;
        use sha3::digest::{ExtendableOutput, Update, XofReader};
        match self {
            Kind::Pure => unreachable!("pure ML-DSA has no pre-hash"),
            Kind::Sha256 => (sha2::Sha256::digest(m).to_vec(), oid::SHA2_256),
            Kind::Sha512 => (sha2::Sha512::digest(m).to_vec(), oid::SHA2_512),
            Kind::Shake128 => {
                let mut xof = sha3::Shake128::default();
                xof.update(m);
                let mut out = vec![0u8; 32];
                xof.finalize_xof().read(&mut out);
                (out, oid::SHAKE_128)
            }
        }
    }
}

struct Layout {
    lam4: usize,
    omega: usize,
    k: usize,
    gamma1: u32,
    beta: u32,
    zbits: usize,
}

fn hint_mutations(sig: &[u8], l: &Layout) -> Vec<(&'static str, Vec<u8>)> {
    let h0 = sig.len() - (l.omega + l.k);
    let y = &sig[h0..];
    let counts: Vec<usize> = (0..l.k).map(|i| y[l.omega + i] as usize).collect();
    let mut out = Vec::new();
    if let Some(i) = (0..l.k - 1).find(|&i| counts[i] > 0) {
        let mut s = sig.to_vec();
        s[h0 + l.omega + i + 1] = (counts[i] - 1) as u8;
        out.push(("hint-count-decreasing", s));
    }
    let mut s = sig.to_vec();
    s[h0 + l.omega + l.k - 1] = (l.omega + 1) as u8;
    out.push(("hint-count-above-omega", s));
    let mut start = 0;
    for &count in &counts[..l.k] {
        if count >= start + 2 {
            let mut s = sig.to_vec();
            s[h0 + start + 1] = s[h0 + start];
            out.push(("hint-position-repeated", s));
            let mut s = sig.to_vec();
            s.swap(h0 + start, h0 + start + 1);
            out.push(("hint-position-decreasing", s));
            break;
        }
        start = count;
    }
    let last = counts[l.k - 1];
    if last < l.omega {
        let mut s = sig.to_vec();
        s[h0 + l.omega - 1] = 1;
        out.push(("hint-tail-nonzero", s));
    }
    out
}

fn set_z0(sig: &[u8], l: &Layout, value: i64) -> Vec<u8> {
    let mut s = sig.to_vec();
    let enc = (l.gamma1 as i64 - value) as u64;
    for b in 0..l.zbits {
        let bit = (enc >> b) & 1;
        let byte = l.lam4 + b / 8;
        s[byte] = (s[byte] & !(1 << (b % 8))) | ((bit as u8) << (b % 8));
    }
    s
}

macro_rules! oracle {
    ($fn:ident, $fips:ident, $lib:ident, $sigty:ident, $rc:ty, $set:literal, $layout:expr) => {
        fn $fn(dir: &std::path::Path, rng: &mut Rng) {
            use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
            use fips204::$fips as F;
            use libcrux_ml_dsa::$lib as L;
            let l: Layout = $layout;
            let mut sign_out = format!(
                "# ML-DSA-{0} external-interface signing cases written by `vectors/oracle`: \
                 fips204\n# 0.5.1's signatures, equal to libcrux-ml-dsa 0.0.12's (pure and \
                 SHAKE128) and ml-dsa\n# 0.1.2's (pure, deterministic). Fields: case kind \
                 sha2_digest seed message ctx\n# rnd(- for {{0}}^32) signature_sha3 pk_sha3 \
                 sk_sha3\n", $set);
            let mut ver_out = format!(
                "# ML-DSA-{0} external-interface verification cases written by `vectors/oracle`: \
                 signatures\n# by fips204 0.5.1, every verdict confirmed by fips204, ml-dsa \
                 0.1.2 and libcrux-ml-dsa\n# 0.0.12 where they implement the case. The first \
                 record is the key. Then: case kind\n# sha2_digest pk(= for the key) message \
                 ctx signature expect name; kind is pure, sha256,\n# sha512 or shake128; expect \
                 is 1, 0 or err (ML-DSA.Verify's ⊥). Wrong lengths follow\n# FIPS 204 §3.6.2; \
                 the oracles take fixed sizes.\n", $set);
            let xi = rng.arr32();
            let (pk, sk) = F::KG::keygen_from_seed(&xi);
            let pkb = pk.clone().into_bytes();
            let skb = sk.clone().into_bytes();
            let kp = L::generate_key_pair(xi);
            assert_eq!(kp.verification_key.as_slice(), &pkb[..]);
            assert_eq!(kp.signing_key.as_slice(), &skb[..]);
            let rc = ml_dsa::SigningKey::<$rc>::from_seed(&xi.into());
            let rc_x = ml_dsa::ExpandedSigningKey::<$rc>::from_seed(&xi.into());
            let rc_vk = ml_dsa::signature::Keypair::verifying_key(&rc);
            assert_eq!(&rc_vk.encode()[..], &pkb[..]);
            let rc_ok = |m: &[u8], ctx: &[u8], s: &[u8]| -> bool {
                let enc = ml_dsa::EncodedSignature::<$rc>::try_from(s).unwrap();
                match ml_dsa::Signature::<$rc>::decode(&enc) {
                    Some(sig) => rc_vk.verify_with_context(m, ctx, &sig),
                    None => false,
                }
            };
            let lib_ok = |kind: Kind, m: &[u8], ctx: &[u8], s: &[u8]| -> Option<bool> {
                let sig = L::$sigty::new(s.try_into().unwrap());
                match kind {
                    Kind::Pure => Some(L::verify(&kp.verification_key, m, ctx, &sig).is_ok()),
                    Kind::Shake128 => Some(
                        L::verify_pre_hashed_shake128(&kp.verification_key, m, ctx, &sig).is_ok(),
                    ),
                    _ => None,
                }
            };
            let fips_ok = |kind: Kind, m: &[u8], ctx: &[u8], s: &[u8]| -> bool {
                let sig: [u8; F::SIG_LEN] = s.try_into().unwrap();
                match kind {
                    Kind::Pure => pk.verify(m, &sig, ctx),
                    Kind::Sha256 | Kind::Sha512 | Kind::Shake128 => {
                        let (ph, oid) = kind.pre_hash(m);
                        pk.hash_verify(&ph, &sig, ctx, &oid)
                    }
                }
            };
            let agree = |kind: Kind, m: &[u8], ctx: &[u8], s: &[u8], want: bool, what: &str| {
                assert_eq!(fips_ok(kind, m, ctx, s), want, "fips204 {what}");
                if let Some(v) = lib_ok(kind, m, ctx, s) {
                    assert_eq!(v, want, "libcrux {what}");
                }
                if kind == Kind::Pure {
                    assert_eq!(rc_ok(m, ctx, s), want, "ml-dsa {what}");
                }
            };
            writeln!(ver_out, "key {}", hex(&pkb)).unwrap();
            let plan: Vec<(Kind, usize, usize, bool)> = vec![
                (Kind::Pure, 0, 0, false),
                (Kind::Pure, 33, 1, true),
                (Kind::Pure, 200, 255, false),
                (Kind::Pure, 1, 17, true),
                (Kind::Sha256, 50, 0, false),
                (Kind::Sha256, 100, 32, true),
                (Kind::Sha512, 50, 0, false),
                (Kind::Sha512, 100, 32, true),
                (Kind::Shake128, 50, 0, false),
                (Kind::Shake128, 100, 32, true),
            ];
            let mut case = 0;
            let mut first: Option<(Kind, Vec<u8>, Vec<u8>, Vec<u8>)> = None;
            let mut first_hash: Option<(Kind, Vec<u8>, Vec<u8>, Vec<u8>)> = None;
            for (kind, mlen, clen, hedged) in plan {
                let m = rng.bytes(mlen);
                let ctx = rng.bytes(clen);
                let rnd = if hedged { rng.arr32() } else { [0u8; 32] };
                let sig = match kind {
                    Kind::Pure => sk.try_sign_with_seed(&rnd, &m, &ctx).unwrap(),
                    Kind::Sha256 | Kind::Sha512 | Kind::Shake128 => {
                        let (ph, oid) = kind.pre_hash(&m);
                        sk.try_hash_sign_with_seed(&rnd, &ph, &ctx, &oid).unwrap()
                    }
                };
                match kind {
                    Kind::Pure => {
                        let s2 = L::sign(&kp.signing_key, &m, &ctx, rnd).unwrap();
                        assert_eq!(s2.as_slice(), &sig[..], "libcrux sign");
                        if !hedged {
                            let s3 = rc_x.sign_deterministic(&m, &ctx).unwrap();
                            assert_eq!(&s3.encode()[..], &sig[..], "ml-dsa sign");
                        }
                    }
                    Kind::Shake128 => {
                        let s2 = L::sign_pre_hashed_shake128(&kp.signing_key, &m, &ctx, rnd).unwrap();
                        assert_eq!(s2.as_slice(), &sig[..], "libcrux pre-hash sign");
                    }
                    _ => {}
                }
                agree(kind, &m, &ctx, &sig, true, "valid");
                let rnd_field = if hedged { hex(&rnd) } else { "-".into() };
                writeln!(sign_out, "{case} {} {} {} {} {} {} {} {} {}", kind.name(),
                    kind.digest(&m), hex(&xi), hex(&m), hex(&ctx), rnd_field, sha3(&sig),
                    sha3(&pkb), sha3(&skb)).unwrap();
                writeln!(ver_out, "{case} {} {} = {} {} {} 1 valid", kind.name(), kind.digest(&m),
                    hex(&m), hex(&ctx), hex(&sig)).unwrap();
                case += 1;
                if kind == Kind::Pure && clen == 1 {
                    first = Some((kind, m.clone(), ctx.clone(), sig.to_vec()));
                }
                if kind == Kind::Sha256 && clen == 32 {
                    first_hash = Some((kind, m.clone(), ctx.clone(), sig.to_vec()));
                }
            }
            let (kind, m, ctx, sig) = first.unwrap();
            let mut neg = |name: &str, kind: Kind, pkf: String, m: &[u8], ctx: &[u8], s: &[u8],
                           expect: &str| {
                writeln!(ver_out, "{case} {} {} {pkf} {} {} {} {expect} {name}", kind.name(),
                    kind.digest(m), hex(m), hex(ctx), hex(s)).unwrap();
                case += 1;
            };
            let mut ctx2 = ctx.clone();
            ctx2[0] ^= 1;
            agree(kind, &m, &ctx2, &sig, false, "other context");
            neg("context-changed", kind, "=".into(), &m, &ctx2, &sig, "0");
            let mut m2 = m.clone();
            m2[0] ^= 0x80;
            agree(kind, &m2, &ctx, &sig, false, "other message");
            neg("message-changed", kind, "=".into(), &m2, &ctx, &sig, "0");
            let mut s2 = sig.clone();
            s2[0] ^= 1;
            agree(kind, &m, &ctx, &s2, false, "c-tilde changed");
            neg("c-tilde-changed", kind, "=".into(), &m, &ctx, &s2, "0");
            let long = vec![7u8; 256];
            assert!(!fips_ok(Kind::Pure, &m, &long, &sig));
            assert!(L::verify(&kp.verification_key, &m, &long, &L::$sigty::new(
                sig[..].try_into().unwrap())).is_err());
            neg("context-256-bytes", Kind::Pure, "=".into(), &m, &long, &sig, "err");
            let (hk, hm, _, hs) = first_hash.unwrap();
            assert!(!fips_ok(hk, &hm, &long, &hs));
            neg("hash-context-256-bytes", hk, "=".into(), &hm, &long, &hs, "0");
            for (name, s) in hint_mutations(&sig, &l) {
                agree(kind, &m, &ctx, &s, false, name);
                neg(name, kind, "=".into(), &m, &ctx, &s, "0");
            }
            for (name, v) in [("z-at-bound", (l.gamma1 - l.beta) as i64),
                              ("z-at-minus-bound", -((l.gamma1 - l.beta) as i64))] {
                let s = set_z0(&sig, &l, v);
                agree(kind, &m, &ctx, &s, false, name);
                neg(name, kind, "=".into(), &m, &ctx, &s, "0");
            }
            let mut longer = sig.clone();
            longer.push(0);
            neg("signature-one-byte-long", kind, "=".into(), &m, &ctx, &longer, "0");
            neg("signature-one-byte-short", kind, "=".into(), &m, &ctx, &sig[..sig.len() - 1], "0");
            neg("public-key-one-byte-short", kind, hex(&pkb[..pkb.len() - 1]), &m, &ctx, &sig, "0");
            std::fs::write(dir.join(format!("oracle-sign-{}.txt", $set)), sign_out).unwrap();
            std::fs::write(dir.join(format!("oracle-verify-{}.txt", $set)), ver_out).unwrap();
        }
    };
}

oracle!(
    gen44,
    ml_dsa_44,
    ml_dsa_44,
    MLDSA44Signature,
    ml_dsa::MlDsa44,
    "44",
    Layout {
        lam4: 32,
        omega: 80,
        k: 4,
        gamma1: 1 << 17,
        beta: 78,
        zbits: 18
    }
);
oracle!(
    gen65,
    ml_dsa_65,
    ml_dsa_65,
    MLDSA65Signature,
    ml_dsa::MlDsa65,
    "65",
    Layout {
        lam4: 48,
        omega: 55,
        k: 6,
        gamma1: 1 << 19,
        beta: 196,
        zbits: 20
    }
);
oracle!(
    gen87,
    ml_dsa_87,
    ml_dsa_87,
    MLDSA87Signature,
    ml_dsa::MlDsa87,
    "87",
    Layout {
        lam4: 64,
        omega: 75,
        k: 8,
        gamma1: 1 << 19,
        beta: 120,
        zbits: 20
    }
);

fn main() {
    let dir = std::env::args().nth(1).map_or_else(
        || std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(".."),
        std::path::PathBuf::from,
    );
    let mut rng = Rng(0x0204_2024);
    gen44(&dir, &mut rng);
    gen65(&dir, &mut rng);
    gen87(&dir, &mut rng);
    std::io::stdout().flush().unwrap();
    println!("ok");
}
