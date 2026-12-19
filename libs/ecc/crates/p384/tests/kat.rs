use ecc_p384::hybrid::{self, NELEM, NSEED};
use ecc_p384::{AffinePoint, Error, Point, PublicKey, Scalar, SecretKey};

const FIELD: usize = 48;

fn vectors(path: &str) -> String {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/vectors/");
    std::fs::read_to_string(format!("{dir}{path}")).expect("vector file")
}

fn hex(text: &str) -> Vec<u8> {
    if text == "-" {
        return Vec::new();
    }
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either).expect("hex digits")
}

fn hex_integer(text: &str) -> Option<[u8; FIELD]> {
    let digits = text.trim_start_matches('0');
    let padded = format!("{digits:0>width$}", width = 2 * FIELD);
    (padded.len() == 2 * FIELD).then(|| hex(&padded).try_into().expect("48 octets"))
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
        assert_eq!(carry, 0, "the integer fits 384 bits");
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

fn uncompressed(x: &[u8; FIELD], y: &[u8; FIELD]) -> Vec<u8> {
    [&[4u8][..], x, y].concat()
}

fn generator_key() -> PublicKey {
    PublicKey::from_sec1(&hybrid::GENERATOR).expect("G is a public key")
}

#[test]
fn pai_kg() {
    let text = vectors("pai/nisttv-P384.txt");
    let g = generator_key();
    let mut k = None;
    let mut x = None;
    let mut count = 0;
    for line in text.lines() {
        match key_value(line) {
            Some(("k", value)) => k = Some(decimal_integer(value)),
            Some(("x", value)) => x = hex_integer(value),
            Some(("y", value)) => {
                let (k, x, y) = (
                    k.take().expect("k"),
                    x.take().expect("x"),
                    hex_integer(value),
                );
                let y = y.expect("y");
                let comb = hybrid::exp(&hybrid::GENERATOR, &scalar(&k)).expect("kG");
                assert_eq!(comb.to_vec(), uncompressed(&x, &y), "kG for k = {k:02x?}");
                let windows = SecretKey::from_bytes(&k).expect("k").diffie_hellman(&g);
                assert_eq!(windows.expect("kG").as_bytes(), &x, "windowed kG");
                count += 1;
            }
            _ => {}
        }
    }
    assert_eq!(count, 52);
}

#[test]
fn cavp_keypair() {
    let text = vectors("cavp/KeyPair-P384.rsp");
    let (mut d, mut qx) = (None, None);
    let mut count = 0;
    for line in text.lines() {
        match key_value(line) {
            Some(("d", value)) => d = hex_integer(value),
            Some(("Qx", value)) => qx = hex_integer(value),
            Some(("Qy", value)) => {
                let key = SecretKey::from_bytes(&d.take().expect("d")).expect("d in [1, n - 1]");
                let q = key.public_key();
                assert_eq!(q.point().x_bytes(), qx.take().expect("Qx"));
                assert_eq!(Some(q.point().y_bytes()), hex_integer(value));
                count += 1;
            }
            _ => {}
        }
    }
    assert_eq!(count, 10);
}

#[test]
fn cavp_pkv() {
    let text = vectors("cavp/PKV-P384.rsp");
    let (mut qx, mut qy) = (None, None);
    let mut count = 0;
    for line in text.lines() {
        match key_value(line) {
            Some(("Qx", value)) => qx = Some(value.to_owned()),
            Some(("Qy", value)) => qy = Some(value.to_owned()),
            Some(("Result", verdict)) => {
                let (x, y) = (qx.take().expect("Qx"), qy.take().expect("Qy"));
                let result = match (hex_integer(&x), hex_integer(&y)) {
                    (Some(x), Some(y)) => PublicKey::from_coordinates(&x, &y),
                    _ => Err(Error::CoordinateOutOfRange),
                };
                match verdict.split_whitespace().nth(1) {
                    Some("(0") => assert!(result.expect("valid").check_order().is_ok()),
                    Some("(1") => assert_eq!(result.err(), Some(Error::CoordinateOutOfRange)),
                    Some("(2") => assert_eq!(result.err(), Some(Error::NotOnCurve)),
                    other => panic!("unknown verdict {other:?}"),
                }
                count += 1;
            }
            _ => {}
        }
    }
    assert_eq!(count, 12);
}

#[test]
fn cavp_cdh() {
    let text = vectors("cavp/KAS_ECC_CDH_PrimitiveTest-P384.txt");
    let mut fields = std::collections::BTreeMap::new();
    let mut count = 0;
    for line in text.lines() {
        let Some((key, value)) = key_value(line) else {
            continue;
        };
        if key != "ZIUT" {
            fields.insert(key.to_owned(), value.to_owned());
            continue;
        }
        let get = |k: &str| hex_integer(&fields[k]).expect("48 octets");
        let d = SecretKey::from_bytes(&get("dIUT")).expect("dIUT in [1, n - 1]");
        let q_iut = d.public_key();
        assert_eq!(
            (q_iut.point().x_bytes(), q_iut.point().y_bytes()),
            (get("QIUTx"), get("QIUTy"))
        );
        let peer = PublicKey::from_coordinates(&get("QCAVSx"), &get("QCAVSy")).expect("QCAVS");
        assert!(peer.check_order().is_ok(), "QCAVS has order n");
        let z = hex(value);
        for encoding in [
            &peer.point().to_uncompressed()[..],
            &peer.point().to_compressed()[..],
        ] {
            let peer = PublicKey::from_sec1(encoding).expect("QCAVS decodes");
            assert_eq!(d.diffie_hellman(&peer).expect("Z").as_bytes()[..], z[..]);
        }
        fields.clear();
        count += 1;
    }
    assert_eq!(count, 25);
}

fn json_string<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let rest = line.trim().strip_prefix(&format!("\"{key}\": \""))?;
    rest.strip_suffix("\",").or_else(|| rest.strip_suffix('"'))
}

fn ecdh(private: &[u8], public: &[u8]) -> Option<Vec<u8>> {
    let start = private
        .iter()
        .position(|b| *b != 0)
        .unwrap_or(private.len());
    let digits = &private[start..];
    if digits.len() > FIELD {
        return None;
    }
    let mut private = [0u8; FIELD];
    private[FIELD - digits.len()..].copy_from_slice(digits);
    let key = SecretKey::from_bytes(&private).ok()?;
    let peer = PublicKey::from_sec1(public).ok()?;
    peer.check_order().ok()?;
    key.diffie_hellman(&peer)
        .ok()
        .map(|z| z.as_bytes().to_vec())
}

#[test]
fn wycheproof_ecdh() {
    let text = vectors("wycheproof/ecdh_secp384r1_ecpoint_test.json");
    let (mut public, mut private, mut shared) = (None, None, None);
    let mut count = 0;
    for line in text.lines() {
        if let Some(value) = json_string(line, "public") {
            public = Some(hex(value));
        } else if let Some(value) = json_string(line, "private") {
            private = Some(hex(value));
        } else if let Some(value) = json_string(line, "shared") {
            shared = Some(hex(value));
        } else if let Some(result) = json_string(line, "result") {
            let (public, private, shared) = (
                public.take().expect("public"),
                private.take().expect("private"),
                shared.take(),
            );
            let expected = (result != "invalid").then(|| shared.expect("shared"));
            assert_eq!(ecdh(&private, &public), expected, "test {count}: {result}");
            count += 1;
        }
    }
    assert_eq!(count, 790);
}

#[test]
fn sec1_edge_cases() {
    let text = vectors("sec1/decode-edge-cases.txt");
    let mut count = 0;
    for line in text
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        let line = line
            .split('#')
            .next()
            .expect("text before a comment")
            .trim();
        let fields: Vec<&str> = line.split(' ').collect();
        let (name, input) = (fields[0], hex(fields[1]));
        let decoded = Point::from_sec1(&input);
        match (&fields[2..], decoded) {
            (["invalid"], result) => assert!(result.is_err(), "{name}: invalid"),
            (["infinity"], Ok(Point::Identity)) => {}
            ([x, y], Ok(Point::Affine(point))) => {
                assert_eq!(Some(point.x_bytes()), hex_integer(x), "{name}: x");
                assert_eq!(Some(point.y_bytes()), hex_integer(y), "{name}: y");
                assert_eq!(reencode(&point, input.len()), input, "{name}: re-encoding");
            }
            (expected, result) => panic!("{name}: expected {expected:?}, got {result:?}"),
        }
        count += 1;
    }
    assert_eq!(count, 51);
}

fn reencode(point: &AffinePoint, len: usize) -> Vec<u8> {
    if len == ecc_p384::COMPRESSED_BYTES {
        point.to_compressed().to_vec()
    } else {
        point.to_uncompressed().to_vec()
    }
}

#[test]
fn random_scalar_edge_cases() {
    let text = vectors("hybrid/random-scalar-edge-cases.txt");
    let mut count = 0;
    for line in text
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        let [name, seed, expected] = line.split(' ').collect::<Vec<_>>()[..] else {
            panic!("unparsed line {line}");
        };
        let got = hybrid::random_scalar(&hex(seed)).map(|s| {
            let mut bytes = [0u8; FIELD];
            s.write_be_bytes(&mut bytes);
            bytes
        });
        match expected {
            "fail" => assert_eq!(got.err(), Some(Error::RejectionSamplingFailed), "{name}"),
            value => assert_eq!(got.ok(), hex_integer(value), "{name}"),
        }
        count += 1;
    }
    assert_eq!(count, 13);
}

fn hybrid_records(text: &str) -> Vec<Vec<(String, String)>> {
    let mut records: Vec<Vec<(String, String)>> = Vec::new();
    for line in text.lines().map(str::trim) {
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
fn hybrid_b3() {
    let records = hybrid_records(&vectors("hybrid/concrete-hybrid-kems-04-B3.txt"));
    for record in &records {
        let get = |k: &str| hex(&record.iter().find(|(key, _)| key == k).expect(k).1);
        let (ek, ct, randomness) = (
            get("encapsulation_key"),
            get("ciphertext"),
            get("randomness"),
        );
        let dk_t: [u8; FIELD] = get("decapsulation_key_t")
            .try_into()
            .expect("Nscalar octets");
        let ek_t = &ek[ek.len() - NELEM..];
        let ct_t = &ct[ct.len() - NELEM..];
        let r_t = &randomness[randomness.len() - NSEED..];
        let dk = scalar(&dk_t);
        assert_eq!(
            hybrid::exp(&hybrid::GENERATOR, &dk).expect("ek_T")[..],
            ek_t[..]
        );
        let sk_e = hybrid::random_scalar(r_t).expect("RandomScalar(r_T)");
        assert_eq!(
            hybrid::exp(&hybrid::GENERATOR, &sk_e).expect("ct_T")[..],
            ct_t[..]
        );
        let sender = hybrid::element_to_shared_secret(&hybrid::exp(ek_t, &sk_e).expect("Exp"));
        let receiver = hybrid::element_to_shared_secret(&hybrid::exp(ct_t, &dk).expect("Exp"));
        assert_eq!(
            sender.expect("ss_T"),
            receiver.expect("ss_T"),
            "ss_T agrees"
        );
    }
    assert_eq!(records.len(), 10);
}
