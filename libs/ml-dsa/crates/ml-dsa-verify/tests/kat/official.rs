use std::path::Path;

use ml_dsa_verify::PreHash;

use crate::signer::{self, Message, Table1};
use crate::suites::rnd_field;
use crate::{Interface, hex, records, set_of, verdict};

const EXPECTED_COUNTS: [(&str, usize); 10] = [
    ("acvp-keygen.txt", 75),
    ("acvp-siggen-tr1.txt", 720),
    ("acvp-siggen.txt", 360),
    ("acvp-sigver.txt", 180),
    ("wycheproof-sign-44.txt", 157),
    ("wycheproof-sign-65.txt", 181),
    ("wycheproof-sign-87.txt", 163),
    ("wycheproof-verify-44.txt", 180),
    ("wycheproof-verify-65.txt", 210),
    ("wycheproof-verify-87.txt", 241),
];

fn pre_hash(name: &str) -> Option<PreHash> {
    Some(match name {
        "SHA2-224" => PreHash::Sha224,
        "SHA2-256" => PreHash::Sha256,
        "SHA2-384" => PreHash::Sha384,
        "SHA2-512" => PreHash::Sha512,
        "SHA2-512/224" => PreHash::Sha512_224,
        "SHA2-512/256" => PreHash::Sha512_256,
        "SHA3-224" => PreHash::Sha3_224,
        "SHA3-256" => PreHash::Sha3_256,
        "SHA3-384" => PreHash::Sha3_384,
        "SHA3-512" => PreHash::Sha3_512,
        "SHAKE-128" => PreHash::Shake128,
        "SHAKE-256" => PreHash::Shake256,
        _ => return None,
    })
}

fn interface(name: &str, hash: &str) -> Result<Interface, String> {
    match (name, pre_hash(hash)) {
        ("pure", _) => Ok(Interface::Pure),
        ("prehash", Some(ph)) => Ok(Interface::PreHash(ph)),
        ("internal", _) => Ok(Interface::Internal),
        ("mu", _) => Ok(Interface::Mu),
        _ => Err(format!("unknown interface {name} or hash {hash}")),
    }
}

fn expected(result: &str) -> Result<bool, String> {
    match result {
        "valid" => Ok(true),
        "invalid" => Ok(false),
        _ => Err(format!("unknown result {result}")),
    }
}

fn keygen(r: &[String]) -> Result<(), String> {
    let p = Table1::of(set_of(&r[1]));
    match signer::keygen_internal(&p, &hex(&r[3])) {
        Some((pk, sk)) if pk == hex(&r[4]) && sk == hex(&r[5]) => Ok(()),
        Some(_) => Err("keys".into()),
        None => Err("no key".into()),
    }
}

type KeyPair = (Vec<u8>, Vec<u8>);

fn signing_keys(p: &Table1, r: &[String]) -> Result<Option<KeyPair>, String> {
    if r[7] == "-" {
        let sk = hex(&r[8]);
        let pk = if r[9] == "-" { None } else { Some(hex(&r[9])) };
        return Ok(Some((sk, pk.unwrap_or_default())));
    }
    let Some((pk, sk)) = signer::keygen_internal(p, &hex(&r[7])) else {
        return Ok(None);
    };
    if (r[9] != "-" && pk != hex(&r[9])) || (r[8] != "-" && sk != hex(&r[8])) {
        return Err("the seed's keys differ".into());
    }
    Ok(Some((sk, pk)))
}

fn sign(r: &[String]) -> Result<(), String> {
    let p = Table1::of(set_of(&r[1]));
    let want = expected(&r[12])?;
    let iface = interface(&r[3], &r[4])?;
    let (ctx, message, rnd) = (hex(&r[5]), hex(&r[10]), rnd_field(&r[6]));
    let keys = signing_keys(&p, r)?;
    let sigma = keys.as_ref().and_then(|(sk, _)| match iface {
        Interface::Pure => signer::sign(&p, sk, &message, &ctx, None, &rnd),
        Interface::PreHash(ph) => signer::sign(&p, sk, &message, &ctx, Some(ph), &rnd),
        Interface::Internal => signer::sign_internal(&p, sk, Message::Formatted(&message), &rnd),
        Interface::Mu => signer::sign_internal(&p, sk, Message::Mu(&message), &rnd),
    });
    match (want, sigma, keys) {
        (false, None, _) => Ok(()),
        (false, Some(_), _) => Err("expected no signature".into()),
        (true, None, _) | (true, Some(_), None) => Err("no signature".into()),
        (true, Some(sigma), Some((sk, pk))) => {
            if sigma != hex(&r[11]) {
                return Err("signature differs".into());
            }
            let pk = if pk.is_empty() {
                signer::pk_from_sk(&p, &sk)
            } else {
                pk
            };
            match verdict(p.set, &pk, iface, &message, &ctx, &sigma) {
                Some(true) => Ok(()),
                got => Err(format!("the crate's verification gave {got:?}")),
            }
        }
    }
}

fn verify(r: &[String]) -> Result<(), String> {
    let set = set_of(&r[1]);
    let want = expected(&r[9])?;
    let iface = interface(&r[3], &r[4])?;
    let got = verdict(
        set,
        &hex(&r[6]),
        iface,
        &hex(&r[7]),
        &hex(&r[5]),
        &hex(&r[8]),
    );
    if (got == Some(true)) == want {
        Ok(())
    } else {
        Err(format!("expected {}, got {got:?}", r[9]))
    }
}

fn check(r: &[String]) -> Result<(), String> {
    let fields = match r[0].as_str() {
        "keygen" => 6,
        "sign" => 13,
        "verify" => 10,
        kind => return Err(format!("unknown kind {kind}")),
    };
    if r.len() != fields {
        return Err(format!("{} fields", r.len()));
    }
    match r[0].as_str() {
        "keygen" => keygen(r),
        "sign" => sign(r),
        _ => verify(r),
    }
}

pub fn run_all(dir: &Path) {
    let results: Vec<(String, usize, usize, Vec<String>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = EXPECTED_COUNTS
            .iter()
            .map(|&(name, expected)| {
                scope.spawn(move || {
                    let path = dir.join(name);
                    assert!(path.is_file(), "{} is missing", path.display());
                    let rs = records(&path);
                    let failures: Vec<String> = rs
                        .iter()
                        .enumerate()
                        .filter_map(|(i, r)| {
                            check(r).err().map(|why| {
                                format!("{name} case {}: {} {} {}: {why}", i + 1, r[0], r[1], r[2])
                            })
                        })
                        .collect();
                    (name.to_owned(), expected, rs.len(), failures)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("an official file's thread"))
            .collect()
    });
    let mut problems = Vec::new();
    let mut total = 0;
    for (name, expected, cases, failures) in results {
        println!("{name}: {cases} cases, {} failures", failures.len());
        total += cases;
        if cases != expected {
            problems.push(format!(
                "{name}: {cases} cases, the Lean runner counts {expected}"
            ));
        }
        problems.extend(failures.into_iter().take(20));
    }
    println!("{total} official cases in {} files", EXPECTED_COUNTS.len());
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
