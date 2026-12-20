use ecc_k256::ecdsa::{self, RecoveryId, Signature};
use ecc_k256::{AffinePoint, Point, ProjectivePoint, PublicKey, Scalar, SecretKey};

const FIELD: usize = 32;
const N_HEX: &str = "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141";

fn vectors(path: &str) -> Vec<u8> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/vectors/");
    std::fs::read(format!("{dir}{path}")).expect("vector file")
}

fn text(path: &str) -> String {
    String::from_utf8(vectors(path)).expect("UTF-8")
}

fn hex(text: &str) -> Vec<u8> {
    let text = text.trim_start_matches("0x");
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

fn hex32(text: &str) -> [u8; FIELD] {
    fixed(&hex(text)).expect("32 octets")
}

fn small(k: u8) -> [u8; FIELD] {
    let mut bytes = [0u8; FIELD];
    bytes[FIELD - 1] = k;
    bytes
}

fn sha256(message: &[u8]) -> [u8; 32] {
    sha2_hmac::sha256(message)
}

fn keccak256(message: &[u8]) -> [u8; 32] {
    keccak_kmac::keccak256(message)
}

fn scalar(bytes: &[u8; FIELD]) -> Scalar {
    let (scalar, below) = Scalar::from_be_bytes(bytes);
    assert!(below.to_bool(), "a vector's scalar is below n");
    scalar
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

#[test]
fn k256_group() {
    let file = text("rustcrypto/k256-0.13.4-group.rs");
    let (add, mul) = file
        .split_once("MUL_TEST_VECTORS")
        .expect("group.rs layout");
    let literals = |s: &str| -> Vec<[u8; FIELD]> {
        s.split("hex!(\"")
            .skip(1)
            .map(|t| hex32(t.split('"').next().expect("a literal")))
            .collect()
    };
    let mut checks = 0;
    for (i, pair) in literals(add).as_chunks::<2>().0.iter().enumerate() {
        let k = u8::try_from(i + 1).expect("small k");
        assert_eq!(
            k_g(&scalar(&small(k))),
            Some((pair[0], pair[1])),
            "ADD {k}G"
        );
        checks += 1;
    }
    for triple in literals(mul).as_chunks::<3>().0 {
        assert_eq!(
            k_g(&scalar(&triple[0])),
            Some((triple[1], triple[2])),
            "MUL"
        );
        checks += 1;
    }
    assert_eq!(checks, 45);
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

fn blobs(data: &[u8], count_first: bool) -> Vec<Vec<u8>> {
    let mut i = 0;
    if count_first {
        i = vlq(data, i).1;
    }
    let (entries, mut i) = {
        let (n, j) = vlq(data, i);
        (n, j)
    };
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

fn key_of(x: &[u8], y: &[u8]) -> Option<PublicKey> {
    let point = AffinePoint::from_coordinates(&fixed(x)?, &fixed(y)?).ok()?;
    Some(PublicKey::from_affine(point))
}

fn decode_signature(sig: &[u8], p1363: bool) -> Option<Signature> {
    let (r, s) = if p1363 {
        if sig.len() != 2 * FIELD {
            return None;
        }
        (sig[..FIELD].try_into().ok()?, sig[FIELD..].try_into().ok()?)
    } else {
        ecc_ecdsa::der::decode_signature::<FIELD>(sig).ok()?
    };
    Signature::from_be_bytes(&r, &s).ok()
}

fn der(signature: &Signature) -> Vec<u8> {
    let bytes = signature.to_bytes();
    let mut out = [0u8; 80];
    let len = ecc_ecdsa::der::encode_signature(&bytes[..FIELD], &bytes[FIELD..], &mut out)
        .expect("a signature fits 80 octets");
    out[..len].to_vec()
}

fn wycheproof_blb(path: &str, count_first: bool, p1363: bool) -> usize {
    let blobs = blobs(&vectors(path), count_first);
    assert_eq!(blobs.len() % 5, 0, "five blobs per record");
    let mut checks = 0;
    for (i, record) in blobs.as_chunks::<5>().0.iter().enumerate() {
        let key = key_of(&record[0], &record[1]).expect("the record's key is valid");
        let pass = record[4] == [1];
        let decoded = decode_signature(&record[3], p1363);
        let got = decoded.is_some_and(|signature| {
            ecdsa::verify_prehash(&key, &sha256(&record[2]), &signature).is_ok()
        });
        assert_eq!(got, pass, "{path} record {i}");
        checks += 1;
        if pass && !p1363 {
            assert_eq!(
                decoded.map(|signature| der(&signature)),
                Some(record[3].clone()),
                "{path} record {i}: DER re-encoding"
            );
            checks += 1;
        }
    }
    checks
}

#[test]
fn wycheproof_der() {
    assert_eq!(
        wycheproof_blb("rustcrypto/k256-0.13.4-wycheproof.blb", false, false),
        521
    );
}

#[test]
fn wycheproof_p1363() {
    assert_eq!(
        wycheproof_blb("rustcrypto/k256-0.14.0-wycheproof-p1316.blb", true, true),
        208
    );
}

#[test]
fn wycheproof_bitcoin() {
    let json: serde_json::Value = serde_json::from_slice(&vectors(
        "wycheproof/ecdsa_secp256k1_sha256_bitcoin_test.json",
    ))
    .expect("JSON");
    let mut checks = 0;
    for group in json["testGroups"].as_array().expect("groups") {
        let public = &group["publicKey"];
        assert_eq!(public["curve"], "secp256k1");
        assert_eq!(group["sha"], "SHA-256");
        let key = PublicKey::from_sec1(&hex(public["uncompressed"].as_str().expect("key")))
            .expect("the group's key decodes");
        for test in group["tests"].as_array().expect("tests") {
            let msg = hex(test["msg"].as_str().expect("msg"));
            let sig = hex(test["sig"].as_str().expect("sig"));
            let decoded = decode_signature(&sig, false);
            let got = decoded.is_some_and(|signature| {
                ecdsa::verify_prehash_low_s(&key, &sha256(&msg), &signature).is_ok()
            });
            let valid = test["result"] == "valid";
            assert_eq!(got, valid, "tcId {}", test["tcId"]);
            checks += 1;
            if valid {
                assert_eq!(decoded.map(|signature| der(&signature)), Some(sig));
                checks += 1;
            }
        }
    }
    assert_eq!(checks, 625);
}

fn address(key: &PublicKey) -> Vec<u8> {
    let uncompressed = key.point().to_uncompressed();
    keccak256(&uncompressed[1..])[12..].to_vec()
}

fn rlp_item(b: &[u8]) -> (&[u8], &[u8]) {
    let t = usize::from(b[0]);
    let rest = &b[1..];
    let long = |len_len: usize| {
        let len = rest[..len_len]
            .iter()
            .fold(0usize, |acc, &x| (acc << 8) | usize::from(x));
        (&rest[len_len..len_len + len], &rest[len_len + len..])
    };
    match t {
        0..0x80 => (&b[..1], rest),
        0x80..=0xb7 => (&rest[..t - 0x80], &rest[t - 0x80..]),
        0xb8..=0xbf => long(t - 0xb7),
        0xc0..=0xf7 => (&rest[..t - 0xc0], &rest[t - 0xc0..]),
        _ => long(t - 0xf7),
    }
}

fn tx_signature(raw: &[u8]) -> (u128, [u8; FIELD], [u8; FIELD]) {
    let body = if raw[0] == 0x02 { &raw[1..] } else { raw };
    let (mut payload, after) = rlp_item(body);
    assert!(after.is_empty(), "one list");
    let mut items = Vec::new();
    while !payload.is_empty() {
        let (item, rest) = rlp_item(payload);
        items.push(item);
        payload = rest;
    }
    let [.., v, r, s] = items.as_slice() else {
        panic!("a signed transaction");
    };
    assert!(v.len() <= 16, "v fits 128 bits");
    let v = v.iter().fold(0u128, |acc, &x| (acc << 8) | u128::from(x));
    (v, fixed(r).expect("r"), fixed(s).expect("s"))
}

#[test]
fn evm_transactions() {
    let json: serde_json::Value =
        serde_json::from_slice(&vectors("evm/evm-transactions.json")).expect("JSON");
    let mut checks = 0;
    for t in json["vectors"].as_array().expect("vectors") {
        let field = |k: &str| t[k].as_str().expect("a string field");
        let name = field("name");
        let key = SecretKey::from_bytes(&hex32(field("secret"))).expect("a valid key");
        let digest = hex32(field("signingHash"));
        let expected = hex(field("address"));
        assert_eq!(address(&key.public_key()), expected, "{name}: address");
        let (v, r, s) = tx_signature(&hex(field("raw")));
        let parity = if t["fee"]["kind"] == "legacy" {
            let chain_id: u128 = field("chainId").parse().expect("a chain id");
            v - (2 * chain_id + 35)
        } else {
            v
        };
        let signature = Signature::from_be_bytes(&r, &s).expect("r and s in range");
        let recovery = RecoveryId::from_byte(u8::try_from(parity).expect("0 or 1")).expect("id");
        assert!(signature.is_low_s(), "{name}: EIP-2");
        let recovered = ecdsa::recover_prehash(&digest, &signature, recovery).expect("recovers");
        assert_eq!(address(&recovered), expected, "{name}: recovered signer");
        let secret =
            ecdsa::recover_prehash_secret(&digest, &signature, recovery).expect("recovers");
        assert_eq!(
            address(&secret),
            expected,
            "{name}: recovered from a secret signature"
        );
        let (signed, id) = ecdsa::sign_prehash(&key, &digest).expect("signs");
        assert_eq!(
            (signed.to_bytes(), id),
            (signature.to_bytes(), recovery),
            "{name}: RFC 6979 signature"
        );
        let (unhardened, id) = ecdsa::sign_prehash_unhardened(&key, &digest).expect("signs");
        assert_eq!(
            (unhardened.to_bytes(), id),
            (signature.to_bytes(), recovery),
            "{name}: RFC 6979 signature without the check"
        );
        checks += 3;
    }
    assert_eq!(checks, 48);
}

fn ecrecover(input: &[u8]) -> Vec<u8> {
    let mut padded = input.to_vec();
    padded.resize(padded.len().max(128), 0);
    let padded = &padded[..128];
    let digest: [u8; 32] = padded[..32].try_into().expect("32 octets");
    let v = &padded[32..64];
    if v[..31].iter().any(|&b| b != 0) || !(27..=28).contains(&v[31]) {
        return Vec::new();
    }
    let r: [u8; 32] = padded[64..96].try_into().expect("32 octets");
    let s: [u8; 32] = padded[96..].try_into().expect("32 octets");
    let Ok(signature) = Signature::from_be_bytes(&r, &s) else {
        return Vec::new();
    };
    let recovery = RecoveryId::new(v[31] == 28, false);
    let public = ecdsa::recover_prehash(&digest, &signature, recovery);
    let secret = ecdsa::recover_prehash_secret(&digest, &signature, recovery);
    assert_eq!(
        public.as_ref().ok().map(|key| key.point().to_compressed()),
        secret.as_ref().ok().map(|key| key.point().to_compressed()),
        "both recoveries agree"
    );
    match public {
        Ok(key) => [vec![0u8; 12], address(&key)].concat(),
        Err(_) => Vec::new(),
    }
}

fn word(x: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; 32 - x.len()];
    out.extend_from_slice(x);
    out
}

#[test]
fn evm_recovery_alloy() {
    let mut checks = 0;
    let h1 = hex("5eb4f5a33c621f32a8622d5f943b6b102994dfe4e5aebbefe69bb1b2aa0fc93e");
    let r1 = hex("48b55bfa915ac795c431978d8a6a992b628d557da5ff759b307d495a36649353");
    let s1 = hex("efffd310ac743f371de3b9f7f9cb56c0b28ad43601b4ab949f53faa07bd2c804");
    let a1 = hex("0f65fe9276bc9a24ae7083ae28e2660ef72df99e");
    assert_eq!(
        ecrecover(&[h1.clone(), word(&[27]), r1.clone(), s1.clone()].concat()),
        [vec![0; 12], a1.clone()].concat()
    );
    let high =
        Signature::from_be_bytes(&fixed(&r1).expect("r"), &fixed(&s1).expect("s")).expect("sig");
    assert!(!high.is_low_s(), "EIP-2 rejects the high s");
    let low = high.normalize_s();
    let digest1: [u8; 32] = h1.clone().try_into().expect("32 octets");
    let recovered = ecdsa::recover_prehash(&digest1, &low, RecoveryId::new(true, false));
    assert_eq!(recovered.map(|k| address(&k)).ok(), Some(a1), "low-s form");
    checks += 3;
    let h2 = keccak256(b"\x19Ethereum Signed Message:\n9Some data").to_vec();
    let r2 = hex("b91467e570a6466aa9e9876cbcd013baba02900b8979d43fe208a4a4f339f5fd");
    let s2 = hex("6007e74cd82e037b800186422fc2da167c747ef045e5d18a5f5d4300f8e1a029");
    let a2 = hex("2c7536e3605d9c16a7a3d7b1898e529396a65c23");
    let good = [h2, word(&[28]), r2, s2].concat();
    assert_eq!(ecrecover(&good), [vec![0; 12], a2].concat());
    checks += 1;
    assert_eq!(checks, 4);
}

#[test]
fn evm_recovery_k256() {
    let mut checks = 0;
    let m = sha256(b"example message");
    for (pk, r, s, v) in [
        (
            "021a7a569e91dbf60581509c7fc946d1003b60c7dee85299538db6353538d59574",
            "ce53abb3721bafc561408ce8ff99c909f7f0b18a2f788649d6470162ab1aa032",
            "3971edc523a6d6453f3fb6128d318d9db1a5ff3386feb1047d9816e780039d52",
            0,
        ),
        (
            "036d6caac248af96f6afa7f904f550253a0f3ef3f5aa2fe6838a95b216691468e2",
            "46c05b6368a44b8810d79859441d819b8e7cdc8bfd371e35c53196f4bcacdb51",
            "35c7facce2a97b95eacba8a586d87b7958aaf8368ab29cee481f76e871dbd9cb",
            1,
        ),
    ] {
        let signature = Signature::from_be_bytes(&hex32(r), &hex32(s)).expect("sig");
        let key = ecdsa::recover_prehash(&m, &signature, RecoveryId::from_byte(v).expect("id"));
        assert_eq!(
            key.map(|k| k.point().to_compressed().to_vec()).ok(),
            Some(hex(pk)),
            "k256 recovery id {v}"
        );
        checks += 1;
    }
    let d = SecretKey::from_bytes(&hex32(
        "4c0883a69102937d6231471b5dbb6204fe5129617082792ae468d01a3f362318",
    ))
    .expect("key");
    let h = keccak256(&hex(
        "e9808504e3b29200831e848094f0109fc8df283027b6285cc889f5aa624eac1f55843b9aca0080018080",
    ));
    let sig = Signature::from_be_bytes(
        &hex32("c9cf86333bcb065d140032ecaab5d9281bde80f21b9687b3e94161de42d51895"),
        &hex32("727a108a0b8d101465414033c3f705a9c7b826e596766046ee1183dbc8aeaa68"),
    )
    .expect("sig");
    let (signed, id) = ecdsa::sign_prehash(&d, &h).expect("signs");
    assert_eq!(
        (signed.to_bytes(), id.to_byte()),
        (sig.to_bytes(), 0),
        "signature and id"
    );
    let recovered = ecdsa::recover_prehash(&h, &sig, RecoveryId::from_byte(0).expect("id"));
    assert_eq!(
        recovered.map(|k| k.point().to_uncompressed()).ok(),
        Some(d.public_key().point().to_uncompressed())
    );
    assert!(ecdsa::verify_prehash(&d.public_key(), &h, &sig).is_ok());
    checks += 3;
    assert_eq!(checks, 5);
}

#[test]
fn evm_recovery_revm() {
    let mut checks = 0;
    let h2 = keccak256(b"\x19Ethereum Signed Message:\n9Some data").to_vec();
    let r2 = hex("b91467e570a6466aa9e9876cbcd013baba02900b8979d43fe208a4a4f339f5fd");
    let s2 = hex("6007e74cd82e037b800186422fc2da167c747ef045e5d18a5f5d4300f8e1a029");
    let a2 = hex("2c7536e3605d9c16a7a3d7b1898e529396a65c23");
    let good = [h2.clone(), word(&[28]), r2.clone(), s2.clone()].concat();
    let empty: Vec<u8> = Vec::new();
    assert_eq!(
        ecrecover(&[h2.clone(), word(&[29]), r2.clone(), s2.clone()].concat()),
        empty
    );
    assert_eq!(
        ecrecover(&[h2.clone(), word(&[1, 28]), r2.clone(), s2.clone()].concat()),
        empty
    );
    assert_eq!(
        ecrecover(&[h2.clone(), word(&[28]), word(&[0]), s2.clone()].concat()),
        empty
    );
    assert_eq!(
        ecrecover(&[h2, word(&[28]), r2, hex(N_HEX)].concat()),
        empty
    );
    assert_eq!(ecrecover(&[]), empty);
    assert_eq!(
        ecrecover(&[good, vec![0xff, 0xff]].concat()),
        [vec![0; 12], a2].concat()
    );
    checks += 6;
    assert_eq!(checks, 6);
}
