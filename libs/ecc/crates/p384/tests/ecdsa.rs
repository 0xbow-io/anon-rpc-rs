use ecc_p384::ecdsa::{self, Signature};
use ecc_p384::{Error, PublicKey};

const FIELD: usize = 48;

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

fn key_value(line: &str) -> Option<(&str, &str)> {
    let (key, value) = line.split_once(" = ")?;
    Some((key.trim(), value.trim()))
}

fn hash(name: &str, message: &[u8]) -> Vec<u8> {
    match name {
        "SHA-224" | "SHA224" => sha2_hmac::sha224(message).to_vec(),
        "SHA-256" | "SHA256" => sha2_hmac::sha256(message).to_vec(),
        "SHA-384" | "SHA384" => sha2_hmac::sha384(message).to_vec(),
        "SHA-512" | "SHA512" => sha2_hmac::sha512(message).to_vec(),
        "SHAKE256" => {
            let mut out = [0u8; 64];
            keccak_kmac::shake256(message, &mut out);
            out.to_vec()
        }
        other => panic!("unknown hash {other}"),
    }
}

fn key_of(x: &[u8], y: &[u8]) -> Option<PublicKey> {
    let key = PublicKey::from_coordinates(&fixed(x)?, &fixed(y)?).ok()?;
    key.check_order().ok()?;
    Some(key)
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
    let mut out = [0u8; 110];
    let len = ecc_ecdsa::der::encode_signature(&bytes[..FIELD], &bytes[FIELD..], &mut out)
        .expect("a signature fits 110 octets");
    out[..len].to_vec()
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

#[test]
fn wycheproof_der() {
    let path = "rustcrypto/p384-0.13.1-wycheproof.blb";
    let blobs = blobs(&vectors(path));
    assert_eq!(blobs.len() % 5, 0, "five blobs per record");
    let mut checks = 0;
    for (i, record) in blobs.as_chunks::<5>().0.iter().enumerate() {
        let key = key_of(&record[0], &record[1]).expect("the record's key is valid");
        let pass = record[4] == [1];
        let decoded = decode_signature(&record[3], false);
        let got = decoded.is_some_and(|signature| {
            verify(&key, &hash("SHA-384", &record[2]), &signature).is_ok()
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
    assert_eq!(checks, 575);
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
        if get("Curve") == "P-384" {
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

fn wycheproof_p1363(path: &str) -> usize {
    let json: json::Value = json::from_slice(&vectors(path)).expect("JSON");
    let mut checks = 0;
    for group in json["testGroups"].as_array().expect("groups") {
        let public = &group["publicKey"];
        assert_eq!(public["curve"], "secp384r1");
        let key = PublicKey::from_sec1(&hex(public["uncompressed"].as_str().expect("key")))
            .expect("the group's key decodes");
        let hash_name = group["sha"].as_str().expect("sha");
        for test in group["tests"].as_array().expect("tests") {
            let msg = hex(test["msg"].as_str().expect("msg"));
            let sig = hex(test["sig"].as_str().expect("sig"));
            let got = decode_signature(&sig, true)
                .is_some_and(|signature| verify(&key, &hash(hash_name, &msg), &signature).is_ok());
            assert_eq!(
                got,
                test["result"] == "valid",
                "{path}: tcId {}",
                test["tcId"]
            );
            checks += 1;
        }
    }
    checks
}

#[test]
fn wycheproof_p1363_sha384() {
    assert_eq!(
        wycheproof_p1363("wycheproof/ecdsa_secp384r1_sha384_p1363_test.json"),
        280
    );
}

#[test]
fn wycheproof_p1363_sha512() {
    assert_eq!(
        wycheproof_p1363("wycheproof/ecdsa_secp384r1_sha512_p1363_test.json"),
        318
    );
}

#[test]
fn wycheproof_p1363_shake256() {
    assert_eq!(
        wycheproof_p1363("wycheproof/ecdsa_secp384r1_shake256_p1363_test.json"),
        314
    );
}

#[test]
fn ring_ecdsa_der() {
    assert_eq!(ring_ecdsa("ring/ecdsa_verify_asn1_tests.txt", false), 45);
}

#[test]
fn ring_ecdsa_fixed() {
    assert_eq!(ring_ecdsa("ring/ecdsa_verify_fixed_tests.txt", true), 13);
}

#[test]
fn cavp_sigver() {
    let file = text("cavp/SigVer-P384.rsp");
    let mut digest_name = String::new();
    let mut fields = std::collections::BTreeMap::new();
    let mut checks = 0;
    for line in file.lines() {
        if let Some((curve, name)) = line
            .strip_prefix('[')
            .and_then(|l| l.strip_suffix(']'))
            .and_then(|l| l.split_once(','))
        {
            assert_eq!(curve, "P-384");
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
            let r = fixed(&hex(&fields["R"])).expect("48 octets");
            let s = fixed(&hex(&fields["S"])).expect("48 octets");
            Signature::from_be_bytes(&r, &s)
                .is_ok_and(|signature| verify(&q, &digest, &signature).is_ok())
        });
        assert_eq!(got, value.starts_with('P'), "{digest_name}: {value}");
        checks += 1;
        fields.clear();
    }
    assert_eq!(checks, 60);
}

fn verify(key: &PublicKey, digest: &[u8], signature: &Signature) -> Result<(), Error> {
    let fixed = ecdsa::verify_prehash(key, digest, signature);
    let vartime = ecc_p384::vartime::verify_prehash(key, digest, signature);
    assert_eq!(fixed, vartime, "the two verifiers disagree");
    fixed
}
