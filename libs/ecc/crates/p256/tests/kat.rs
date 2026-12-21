use ecc_p256::ecdsa::{self, Signature};
use ecc_p256::hybrid::{self, NELEM, NSCALAR, NSEED};
use ecc_p256::{
    AffinePoint, Error, Point, ProjectivePoint, PublicKey, Scalar, SecretKey, reduce_scalar,
};

const FIELD: usize = 32;

fn vectors(path: &str) -> Vec<u8> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/vectors/");
    std::fs::read(format!("{dir}{path}")).expect("vector file")
}

fn text(path: &str) -> String {
    String::from_utf8(vectors(path)).expect("UTF-8")
}

fn hex(text: &str) -> Vec<u8> {
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either).expect("hex digits")
}

fn fixed(bytes: &[u8]) -> Option<[u8; FIELD]> {
    let start = bytes.iter().position(|&b| b != 0).unwrap_or(bytes.len());
    let digits = &bytes[start..];
    if digits.len() > FIELD {
        return None;
    }
    let mut out = [0u8; FIELD];
    out[FIELD - digits.len()..].copy_from_slice(digits);
    Some(out)
}

fn hex_integer(text: &str) -> Option<[u8; FIELD]> {
    let digits = text.trim_start_matches('0');
    let padded = format!("{digits:0>width$}", width = 2 * FIELD);
    (padded.len() == 2 * FIELD).then(|| hex(&padded).try_into().expect("32 octets"))
}

fn hex32(text: &str) -> [u8; FIELD] {
    hex_integer(text).expect("32 octets")
}

fn decimal_integer(text: &str) -> [u8; FIELD] {
    let mut out = [0u8; FIELD];
    for digit in text.bytes() {
        assert!(digit.is_ascii_digit(), "decimal digit");
        let mut carry = u32::from(digit - b'0');
        for byte in out.iter_mut().rev() {
            let value = u32::from(*byte) * 10 + carry;
            *byte = value.to_be_bytes()[3];
            carry = value >> 8;
        }
        assert_eq!(carry, 0, "the integer fits 256 bits");
    }
    out
}

fn key_value(line: &str) -> Option<(&str, &str)> {
    let (key, value) = line.split_once(" = ")?;
    Some((key.trim(), value.trim()))
}

fn scalar(bytes: &[u8; FIELD]) -> Scalar {
    let (scalar, below) = Scalar::from_be_bytes(bytes);
    assert!(below.to_bool(), "a vector's scalar is below n");
    scalar
}

fn scalar_bytes(scalar: &Scalar) -> [u8; FIELD] {
    let mut out = [0u8; FIELD];
    scalar.write_be_bytes(&mut out);
    out
}

fn hash(name: &str, message: &[u8]) -> Vec<u8> {
    match name {
        "SHA-224" | "SHA224" => sha2_hmac::sha224(message).to_vec(),
        "SHA-256" | "SHA256" => sha2_hmac::sha256(message).to_vec(),
        "SHA-384" | "SHA384" => sha2_hmac::sha384(message).to_vec(),
        "SHA-512" | "SHA512" => sha2_hmac::sha512(message).to_vec(),
        other => panic!("unknown hash {other}"),
    }
}

fn affine(point: &ProjectivePoint) -> Option<AffinePoint> {
    match point.to_point() {
        Point::Identity => None,
        Point::Affine(affine) => Some(affine),
    }
}

fn coordinates(point: &ProjectivePoint) -> Option<([u8; FIELD], [u8; FIELD])> {
    affine(point).map(|a| (a.x_bytes(), a.y_bytes()))
}

fn k_g(k: &Scalar) -> Option<([u8; FIELD], [u8; FIELD])> {
    let comb = coordinates(&ProjectivePoint::mul_base(k));
    let windows = coordinates(&ProjectivePoint::GENERATOR.mul(k));
    assert_eq!(comb, windows, "the comb and the windows agree");
    comb
}

fn uncompressed(x: &[u8; FIELD], y: &[u8; FIELD]) -> Vec<u8> {
    [&[4u8][..], x, y].concat()
}

fn key_of(x: &[u8], y: &[u8]) -> Option<PublicKey> {
    let point = AffinePoint::from_coordinates(&fixed(x)?, &fixed(y)?).ok()?;
    Some(PublicKey::from_affine(point))
}

#[test]
fn pai_kg() {
    let file = text("pai/nisttv-P256.txt");
    let (mut k, mut x) = (None, None);
    let mut checks = 0;
    for line in file.lines() {
        match key_value(line) {
            Some(("k", value)) => k = Some(decimal_integer(value)),
            Some(("x", value)) => x = hex_integer(value),
            Some(("y", value)) => {
                let (k, x, y) = (k.take().expect("k"), x.take().expect("x"), hex32(value));
                let k = scalar(&k);
                assert_eq!(k_g(&k), Some((x, y)), "kG");
                checks += 1;
                let encoded = hybrid::exp(&hybrid::GENERATOR, &k).expect("kG is finite");
                assert_eq!(encoded.to_vec(), uncompressed(&x, &y), "encoded kG");
                checks += 1;
            }
            _ => {}
        }
    }
    assert_eq!(checks, 104);
}

#[test]
fn cavp_keypair() {
    let file = text("cavp/KeyPair-P256.rsp");
    let (mut d, mut qx) = (None, None);
    let mut checks = 0;
    for line in file.lines() {
        match key_value(line) {
            Some(("d", value)) => d = hex_integer(value),
            Some(("Qx", value)) => qx = hex_integer(value),
            Some(("Qy", value)) => {
                let key = SecretKey::from_bytes(&d.take().expect("d")).expect("d in [1, n - 1]");
                let q = key.public_key();
                assert_eq!(
                    (q.point().x_bytes(), Some(q.point().y_bytes())),
                    (qx.take().expect("Qx"), hex_integer(value))
                );
                checks += 1;
            }
            _ => {}
        }
    }
    assert_eq!(checks, 10);
}

#[test]
fn cavp_pkv() {
    let file = text("cavp/PKV-P256.rsp");
    let (mut qx, mut qy) = (None, None);
    let mut checks = 0;
    for line in file.lines() {
        match key_value(line) {
            Some(("Qx", value)) => qx = Some(value.to_owned()),
            Some(("Qy", value)) => qy = Some(value.to_owned()),
            Some(("Result", verdict)) => {
                let (x, y) = (qx.take().expect("Qx"), qy.take().expect("Qy"));
                let result = match (hex_integer(&x), hex_integer(&y)) {
                    (Some(x), Some(y)) => AffinePoint::from_coordinates(&x, &y),
                    _ => Err(Error::CoordinateOutOfRange),
                };
                match verdict.split_whitespace().nth(1) {
                    Some("(0") => assert!(result.is_ok(), "valid: {x}"),
                    Some("(1") => assert_eq!(result.err(), Some(Error::CoordinateOutOfRange)),
                    Some("(2") => assert_eq!(result.err(), Some(Error::NotOnCurve)),
                    other => panic!("unknown verdict {other:?}"),
                }
                checks += 1;
            }
            _ => {}
        }
    }
    assert_eq!(checks, 12);
}

#[test]
fn cavp_cdh() {
    let file = text("cavp/KAS_ECC_CDH_PrimitiveTest-P256.txt");
    let mut fields = std::collections::BTreeMap::new();
    let mut checks = 0;
    for line in file.lines() {
        let Some((key, value)) = key_value(line) else {
            continue;
        };
        if key != "ZIUT" {
            fields.insert(key.to_owned(), value.to_owned());
            continue;
        }
        let get = |k: &str| hex32(&fields[k]);
        let d = SecretKey::from_bytes(&get("dIUT")).expect("dIUT in [1, n - 1]");
        let q_iut = d.public_key();
        assert_eq!(
            (q_iut.point().x_bytes(), q_iut.point().y_bytes()),
            (get("QIUTx"), get("QIUTy"))
        );
        checks += 1;
        let peer = PublicKey::from_affine(
            AffinePoint::from_coordinates(&get("QCAVSx"), &get("QCAVSy")).expect("QCAVS"),
        );
        let z = hex(value);
        assert_eq!(d.diffie_hellman(&peer).expect("Z").as_bytes()[..], z[..]);
        checks += 1;
        for encoding in [
            &peer.point().to_uncompressed()[..],
            &peer.point().to_compressed()[..],
        ] {
            let peer = PublicKey::from_sec1(encoding).expect("QCAVS decodes");
            assert_eq!(d.diffie_hellman(&peer).expect("Z").as_bytes()[..], z[..]);
            checks += 1;
        }
        fields.clear();
    }
    assert_eq!(checks, 100);
}

fn hybrid_records(file: &str) -> Vec<Vec<(String, String)>> {
    let mut records: Vec<Vec<(String, String)>> = Vec::new();
    for line in file.lines().map(str::trim) {
        if let Some((key, value)) = key_value(line) {
            if key == "seed" {
                records.push(Vec::new());
            }
            if let Some(record) = records.last_mut() {
                record.push((key.to_owned(), value.to_owned()));
            }
        } else if !line.is_empty()
            && line.bytes().all(|b| b.is_ascii_hexdigit())
            && let Some((_, value)) = records.last_mut().and_then(|r| r.last_mut())
        {
            value.push_str(line);
        }
    }
    records
}

#[test]
fn hybrid_b1() {
    let records = hybrid_records(&text("hybrid/concrete-hybrid-kems-04-B1.txt"));
    let mut checks = 0;
    for record in &records {
        let get = |k: &str| hex(&record.iter().find(|(key, _)| key == k).expect(k).1);
        let (seed, randomness, ek, ct, dk_t) = (
            get("seed"),
            get("randomness"),
            get("encapsulation_key"),
            get("ciphertext"),
            get("decapsulation_key_t"),
        );
        assert_eq!(
            (seed.len(), randomness.len(), ek.len(), ct.len(), dk_t.len()),
            (32, 32 + NSEED, 1184 + NELEM, 1088 + NELEM, NSCALAR),
            "lengths"
        );
        checks += 1;
        let ek_t = &ek[ek.len() - NELEM..];
        let ct_t = &ct[ct.len() - NELEM..];
        let r_t = &randomness[randomness.len() - NSEED..];
        let dk = scalar(&dk_t.try_into().expect("Nscalar octets"));
        assert_eq!(
            hybrid::exp(&hybrid::GENERATOR, &dk).expect("ek_T")[..],
            ek_t[..]
        );
        checks += 1;
        let sk_e = hybrid::random_scalar(r_t).expect("RandomScalar(r_T)");
        assert_eq!(
            hybrid::exp(&hybrid::GENERATOR, &sk_e).expect("ct_T")[..],
            ct_t[..]
        );
        checks += 1;
        let sender = hybrid::element_to_shared_secret(&hybrid::exp(ek_t, &sk_e).expect("Exp"));
        let receiver = hybrid::element_to_shared_secret(&hybrid::exp(ct_t, &dk).expect("Exp"));
        assert_eq!(
            sender.expect("ss_T"),
            receiver.expect("ss_T"),
            "ss_T agrees"
        );
        checks += 1;
    }
    assert_eq!(checks, 40);
}

/// Both verifiers on one input: the constant-time one and the variable-time one must agree.
fn verify(key: &PublicKey, digest: &[u8], signature: &Signature) -> Result<(), Error> {
    let fixed = ecdsa::verify_prehash(key, digest, signature);
    let vartime = ecc_p256::vartime::verify_prehash(key, digest, signature);
    assert_eq!(fixed, vartime, "the two verifiers disagree");
    fixed
}

fn vlq(data: &[u8], mut i: usize) -> (usize, usize) {
    let mut value = 0usize;
    for _ in 0..10 {
        let byte = data[i];
        i += 1;
        value += usize::from(byte & 0x7f);
        if byte < 0x80 {
            return (value, i);
        }
        value = (value + 1) << 7;
    }
    panic!("a quantity of at most 10 octets");
}

fn blobs(data: &[u8]) -> Vec<Vec<u8>> {
    let (entries, mut i) = vlq(data, 0);
    let mut table = Vec::new();
    for _ in 0..entries {
        let (len, j) = vlq(data, i);
        table.push(data[j..j + len].to_vec());
        i = j + len;
    }
    let mut out = Vec::new();
    while i < data.len() {
        let (v, j) = vlq(data, i);
        if v % 2 == 1 {
            out.push(table[v / 2].clone());
            i = j;
        } else {
            out.push(data[j..j + v / 2].to_vec());
            i = j + v / 2;
        }
    }
    assert_eq!(i, data.len(), "the blobs end with the file");
    out
}

fn decode_signature(sig: &[u8], p1363: bool) -> Option<Signature> {
    if p1363 {
        Signature::from_bytes(sig.try_into().ok()?).ok()
    } else {
        Signature::from_der(sig).ok()
    }
}

fn der(signature: &Signature) -> Vec<u8> {
    let bytes = signature.to_bytes();
    let mut out = [0u8; 80];
    let len = ecc_ecdsa::der::encode_signature(&bytes[..FIELD], &bytes[FIELD..], &mut out)
        .expect("a signature fits 80 octets");
    out[..len].to_vec()
}

#[test]
fn wycheproof_der() {
    let path = "rustcrypto/p256-0.13.2-wycheproof.blb";
    let blobs = blobs(&vectors(path));
    assert_eq!(blobs.len() % 5, 0, "five blobs per record");
    let mut checks = 0;
    for (i, record) in blobs.as_chunks::<5>().0.iter().enumerate() {
        let key = key_of(&record[0], &record[1]).expect("the record's key is valid");
        let pass = record[4] == [1];
        let decoded = decode_signature(&record[3], false);
        let got = decoded.is_some_and(|signature| {
            verify(&key, &hash("SHA-256", &record[2]), &signature).is_ok()
        });
        assert_eq!(got, pass, "record {i}");
        checks += 1;
        if pass {
            assert_eq!(
                decoded.map(|signature| der(&signature)),
                Some(record[3].clone()),
                "record {i}: DER re-encoding"
            );
            checks += 1;
        }
    }
    assert_eq!(checks, 533);
}

fn ring_ecdsa(path: &str, fixed_length: bool) -> usize {
    let file = text(path);
    let mut fields: Vec<(String, String)> = Vec::new();
    let mut checks = 0;
    for line in file.lines() {
        let Some((key, value)) = key_value(line) else {
            continue;
        };
        if key != "Result" {
            fields.push((key.to_owned(), value.to_owned()));
            continue;
        }
        let get = |k: &str| {
            fields
                .iter()
                .find(|(key, _)| key == k)
                .map(|(_, v)| v.as_str())
                .expect(k)
        };
        if get("Curve") == "P-256" {
            let msg = get("Msg");
            let msg = match msg.strip_prefix('"') {
                Some(quoted) => quoted.trim_end_matches('"').as_bytes().to_vec(),
                None => hex(msg),
            };
            let got = PublicKey::from_sec1(&hex(get("Q"))).is_ok_and(|key| {
                decode_signature(&hex(get("Sig")), fixed_length).is_some_and(|signature| {
                    verify(&key, &hash(get("Digest"), &msg), &signature).is_ok()
                })
            });
            assert_eq!(got, value.starts_with('P'), "{path}: Sig = {}", get("Sig"));
            checks += 1;
        }
        fields.clear();
    }
    checks
}

#[test]
fn ring_ecdsa_der() {
    assert_eq!(ring_ecdsa("ring/ecdsa_verify_asn1_tests.txt", false), 45);
}

#[test]
fn ring_ecdsa_fixed() {
    assert_eq!(ring_ecdsa("ring/ecdsa_verify_fixed_tests.txt", true), 13);
}

fn cavp_section(line: &str) -> Option<(&str, &str)> {
    line.strip_prefix('[')?.strip_suffix(']')?.split_once(',')
}

fn sign_with(secret: &Scalar, nonce: &Scalar, digest: &[u8]) -> ([u8; FIELD], [u8; FIELD]) {
    let x_r = affine(&ProjectivePoint::mul_base(nonce)).expect("kG is finite");
    let r = reduce_scalar(&x_r.x_bytes());
    let used = digest.len().min(FIELD);
    let mut hash = [0u8; FIELD];
    hash[FIELD - used..].copy_from_slice(&digest[..used]);
    let s = nonce
        .invert()
        .mul(&reduce_scalar(&hash).add(&r.mul(secret)));
    (scalar_bytes(&r), scalar_bytes(&s))
}

#[test]
fn cavp_siggen() {
    let file = text("cavp/SigGen-P256.txt");
    let mut digest_name = String::new();
    let mut fields = std::collections::BTreeMap::new();
    let mut checks = 0;
    for line in file.lines() {
        if let Some((curve, name)) = cavp_section(line) {
            assert_eq!(curve, "P-256");
            digest_name = name.to_owned();
            continue;
        }
        let Some((key, value)) = key_value(line) else {
            continue;
        };
        fields.insert(key.to_owned(), value.to_owned());
        if key != "S" {
            continue;
        }
        let get = |k: &str| hex32(&fields[k]);
        let digest = hash(&digest_name, &hex(&fields["Msg"]));
        let key = SecretKey::from_bytes(&get("d")).expect("d in [1, n - 1]");
        let q = key.public_key();
        assert_eq!(
            (q.point().x_bytes(), q.point().y_bytes()),
            (get("Qx"), get("Qy"))
        );
        checks += 1;
        let (r, s) = (get("R"), get("S"));
        assert_eq!(
            sign_with(key.scalar(), &scalar(&get("k")), &digest),
            (r, s),
            "{digest_name} d = {}",
            fields["d"]
        );
        checks += 1;
        let signature = Signature::from_be_bytes(&r, &s).expect("r and s in range");
        assert!(verify(&q, &digest, &signature).is_ok());
        checks += 1;
        fields.clear();
    }
    assert_eq!(checks, 180);
}

#[test]
fn cavp_sigver() {
    let file = text("cavp/SigVer-P256.rsp");
    let mut digest_name = String::new();
    let mut fields = std::collections::BTreeMap::new();
    let mut checks = 0;
    for line in file.lines() {
        if let Some((curve, name)) = cavp_section(line) {
            assert_eq!(curve, "P-256");
            digest_name = name.to_owned();
            continue;
        }
        let Some((key, value)) = key_value(line) else {
            continue;
        };
        if key != "Result" {
            fields.insert(key.to_owned(), value.to_owned());
            continue;
        }
        let digest = hash(&digest_name, &hex(&fields["Msg"]));
        let got = key_of(&hex(&fields["Qx"]), &hex(&fields["Qy"])).is_some_and(|q| {
            Signature::from_be_bytes(&hex32(&fields["R"]), &hex32(&fields["S"]))
                .is_ok_and(|signature| verify(&q, &digest, &signature).is_ok())
        });
        assert_eq!(got, value.starts_with('P'), "{digest_name}: {value}");
        checks += 1;
        fields.clear();
    }
    assert_eq!(checks, 60);
}

#[test]
fn rfc6979() {
    let file = text("rfc6979/rfc6979.txt");
    let mut checks = 0;
    for line in file
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        match line.split(' ').collect::<Vec<_>>()[..] {
            ["sig", "P-256", d, qx, qy, msg, r, s] => {
                let key = SecretKey::from_bytes(&hex32(d)).expect("d");
                let q = key.public_key();
                assert_eq!(
                    (q.point().x_bytes(), q.point().y_bytes()),
                    (hex32(qx), hex32(qy)),
                    "{msg}: Q = dG"
                );
                let digest = hash("SHA-256", msg.as_bytes());
                let signature = ecdsa::sign_prehash(&key, &digest).expect("signs");
                assert_eq!(
                    signature.to_bytes(),
                    [hex32(r), hex32(s)].concat()[..],
                    "{msg}: deterministic signature"
                );
                assert!(verify(&q, &digest, &signature).is_ok());
                assert_eq!(
                    ecdsa::sign_prehash_unhardened(&key, &digest)
                        .expect("signs")
                        .to_bytes(),
                    signature.to_bytes(),
                    "{msg}: deterministic signature without the check"
                );
                checks += 3;
            }
            ["k", "P-256", d, msg, k] => {
                let h1 = scalar_bytes(&reduce_scalar(
                    &hash("SHA-256", msg.as_bytes()).try_into().expect("32"),
                ));
                let mut nonces = ecc_ecdsa::Nonces::new(&hex32(d), &h1);
                let mut candidate = nonces.candidate();
                for _ in 1..ecc_ecdsa::MAX_CANDIDATES {
                    let (value, below) = Scalar::from_be_bytes(&candidate);
                    if below.and(value.is_zero().complement()).to_bool() {
                        break;
                    }
                    nonces.reject();
                    candidate = nonces.candidate();
                }
                assert_eq!(candidate, hex32(k), "{msg}: k");
                checks += 1;
            }
            ["sig" | "k", "P-384", ..] => {}
            _ => panic!("unparsed line {line}"),
        }
    }
    assert_eq!(checks, 10);
}
