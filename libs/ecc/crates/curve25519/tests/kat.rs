use ed25519::SigningKey;
use x25519::BASE_POINT;

fn vectors(name: &str) -> String {
    let path = format!("{}/../../lean/vectors/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {path}: {e}"))
}

fn hex(text: &str) -> Vec<u8> {
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either).expect("hex digits")
}

fn fixed<const N: usize>(text: &str) -> [u8; N] {
    hex(text).try_into().expect("the vector's length")
}

fn records(text: &str) -> impl Iterator<Item = Vec<&str>> {
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| line.split_whitespace().collect())
}

#[test]
fn x25519_rfc7748() {
    let mut checks = 0;
    for words in records(&vectors("rfc7748/x25519.txt")) {
        match words.as_slice() {
            ["single", k, u, out] => {
                assert_eq!(
                    x25519::x25519(&fixed(k), &fixed(u)),
                    fixed(out),
                    "§5.2 k = {k}"
                );
                checks += 1;
            }
            ["iterate", n, out] => {
                let (mut k, mut u) = (BASE_POINT, BASE_POINT);
                for _ in 0..n.parse::<u32>().expect("a count") {
                    let next = x25519::x25519(&k, &u);
                    u = k;
                    k = next;
                }
                assert_eq!(k, fixed(out), "§5.2 {n} iterations");
                checks += 1;
            }
            ["dh", a, ka, b, kb, shared] => {
                let (a, b) = (fixed(a), fixed(b));
                assert_eq!(
                    x25519::x25519_base(&a),
                    fixed(ka),
                    "§6.1 Alice's public key"
                );
                assert_eq!(x25519::x25519_base(&b), fixed(kb), "§6.1 Bob's public key");
                assert_eq!(x25519::x25519(&a, &fixed(kb)), fixed(shared), "§6.1 shared");
                assert_eq!(x25519::x25519(&b, &fixed(ka)), fixed(shared), "§6.1 shared");
                checks += 3;
            }
            other => panic!("unparsed line {other:?}"),
        }
    }
    assert_eq!(checks, 7, "the Lean suite's count");
}

#[test]
fn x25519_wycheproof() {
    let mut checks = 0;
    for words in records(&vectors("wycheproof/x25519_wycheproof.txt")) {
        let [id, result, _flags, private, public, shared] = words.as_slice() else {
            panic!("unparsed line {words:?}");
        };
        assert!(
            matches!(*result, "valid" | "acceptable"),
            "tcId {id}: {result}"
        );
        let out = x25519::x25519(&fixed(private), &fixed(public));
        assert_eq!(out, fixed(shared), "tcId {id}");
        assert_eq!(
            x25519::is_contributory(&out).to_bool(),
            out != [0; 32],
            "tcId {id}: contributory"
        );
        checks += 1;
    }
    assert_eq!(checks, 518, "the Lean suite's count");
}

#[test]
fn x25519_batch() {
    for words in records(&vectors("rfc7748/x25519.txt")) {
        if let ["single", k, u, out] = words.as_slice() {
            let mut batch = [fixed(u); 5];
            x25519::x25519_batch_in_place(&fixed(k), &mut batch);
            assert_eq!(batch, [fixed(out); 5], "§5.2 k = {k}");
        }
    }
    let cases: Vec<([u8; 32], [u8; 32], [u8; 32])> =
        records(&vectors("wycheproof/x25519_wycheproof.txt"))
            .map(|words| (fixed(words[3]), fixed(words[4]), fixed(words[5])))
            .collect();
    let publics: Vec<[u8; 32]> = cases.iter().map(|case| case.1).collect();
    let mut out = vec![[0; 32]; publics.len()];
    for (index, (private, _, shared)) in cases.iter().enumerate().step_by(37) {
        x25519::x25519_batch(private, &publics, &mut out).expect("equal lengths");
        assert_eq!(out[index], *shared, "case {index}");
        for (public, got) in publics.iter().zip(&out) {
            assert_eq!(*got, x25519::x25519(private, public), "case {index}");
        }
    }
    let mut short = [[0; 32]; 2];
    assert_eq!(
        x25519::x25519_batch(&[1; 32], &[BASE_POINT; 3], &mut short),
        Err(x25519::LengthMismatch {
            points: 3,
            outputs: 2
        })
    );
}

#[test]
fn ed25519_ring() {
    let rfc = [
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
        "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
        "278117fc144c72340f67d0f2316e8386ceffbf2b2428c9c51fef7c597f1d426e",
        "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf",
    ];
    let text = vectors("ring/ed25519_tests.txt");
    let mut fields: Vec<(&str, &str)> = Vec::new();
    let mut checks = 0;
    for line in text.lines() {
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        let (key, value) = (key.trim(), value.trim());
        if key != "SIG" {
            fields.push((key, value));
            continue;
        }
        let get = |name: &str| {
            let value = fields
                .iter()
                .find(|(key, _)| *key == name)
                .unwrap_or_else(|| panic!("{name} before SIG"))
                .1;
            if value == "\"\"" {
                Vec::new()
            } else {
                hex(value)
            }
        };
        let (seed, public, message) = (get("SEED"), get("PUB"), get("MESSAGE"));
        let (seed, public): ([u8; 32], [u8; 32]) =
            (seed.try_into().expect("32"), public.try_into().expect("32"));
        let signature: [u8; 64] = fixed(value);
        let key = SigningKey::from_seed(&seed);
        assert_eq!(key.public_key(), &public, "public key");
        assert_eq!(key.sign(&message), Ok(signature), "signature");
        assert_eq!(
            key.sign_unhardened(&message),
            signature,
            "unhardened signature"
        );
        assert_eq!(ed25519::verify(&public, &message, &signature), Ok(()));
        assert_eq!(
            ed25519::verify_strict(&public, &message, &signature),
            Ok(())
        );
        checks += 4;
        if rfc.iter().any(|name| hex(name) == public) {
            let mut flipped = message.clone();
            match flipped.first_mut() {
                Some(first) => *first ^= 1,
                None => flipped.push(1),
            }
            assert!(ed25519::verify(&public, &flipped, &signature).is_err());
            assert!(ed25519::verify_strict(&public, &flipped, &signature).is_err());
            checks += 1;
        }
        fields.clear();
    }
    assert_eq!(checks, 2061, "the Lean suite's count");
}

#[test]
fn ed25519_stellar_edges() {
    let mut checks = 0;
    for words in records(&vectors("ed25519/stellar-edge-cases.txt")) {
        let ["case", name, public, message, signature, rfc, stellar] = words.as_slice() else {
            panic!("unparsed line {words:?}");
        };
        let (public, message, signature) = (fixed(public), hex(message), fixed(signature));
        let verdict = |accept: bool| if accept { "accept" } else { "reject" };
        assert_eq!(
            verdict(ed25519::verify(&public, &message, &signature).is_ok()),
            *rfc,
            "{name}: RFC 8032"
        );
        assert_eq!(
            verdict(ed25519::verify_strict(&public, &message, &signature).is_ok()),
            *stellar,
            "{name}: Stellar"
        );
        checks += 2;
    }
    assert_eq!(checks, 30, "the Lean suite's count");
}
