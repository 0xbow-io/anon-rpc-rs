mod official;
mod signer;
mod suites;

use std::collections::BTreeMap;
use std::path::Path;

use ml_dsa_verify::{KeyError, ParameterSet, PreHash, Refusal, VerifyingKey, kat};

const VECTORS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/vectors");

const VECTORS_FULL: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/vectors-full");

const REQUIRE_FULL: &str = "ML_DSA_REQUIRE_VECTORS_FULL";

pub type Record = Vec<String>;

pub struct Case {
    pub f: Record,
    pub set: Option<ParameterSet>,
    pub key: Option<Vec<u8>>,
}

impl Case {
    pub fn set(&self) -> ParameterSet {
        self.set.expect("the file's name ends in its parameter set")
    }

    pub fn hex(&self, i: usize) -> Vec<u8> {
        hex(&self.f[i])
    }
}

pub type Check = fn(&Case) -> Option<String>;

pub fn hex(text: &str) -> Vec<u8> {
    if text == "-" {
        return Vec::new();
    }
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either).expect("hex digits")
}

pub fn set_of(text: &str) -> ParameterSet {
    match text {
        "44" => ParameterSet::MlDsa44,
        "65" => ParameterSet::MlDsa65,
        "87" => ParameterSet::MlDsa87,
        _ => panic!("unknown parameter set {text}"),
    }
}

pub fn sha3(data: &[u8]) -> Vec<u8> {
    keccak_kmac::sha3_256(data).to_vec()
}

#[derive(Clone, Copy, Debug)]
pub enum Interface {
    Pure,
    PreHash(PreHash),
    Internal,
    Mu,
}

pub fn verdict(
    set: ParameterSet,
    pk: &[u8],
    interface: Interface,
    message: &[u8],
    ctx: &[u8],
    signature: &[u8],
) -> Option<bool> {
    let key = match VerifyingKey::decode(set, pk) {
        Ok(key) => key,
        Err(KeyError::Length) => return Some(false),
    };
    let result = match interface {
        Interface::Pure => key.verify(message, ctx, signature),
        Interface::PreHash(pre_hash) => key.verify_prehash(pre_hash, message, ctx, signature),
        Interface::Internal => kat::verify_internal(&key, message, signature),
        Interface::Mu => match <&[u8; 64]>::try_from(message) {
            Ok(mu) => kat::verify_mu(&key, mu, signature),
            Err(_) => Err(Refusal::SignatureLength),
        },
    };
    match (interface, result) {
        (_, Ok(())) => {
            assert_eq!(
                (pk.len(), signature.len()),
                (set.public_key_len(), set.signature_len()),
                "a key and signature that verify have {set:?}'s lengths"
            );
            Some(true)
        }
        (Interface::Pure, Err(Refusal::ContextTooLong)) => None,
        (_, Err(_)) => Some(false),
    }
}

pub fn records(path: &Path) -> Vec<Record> {
    std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| line.split(' ').map(str::to_owned).collect())
        .collect()
}

fn run_file(dir: &Path, name: &str, check: Check) -> (usize, Vec<String>) {
    let mut rs = records(&dir.join(name));
    let set = ["44", "65", "87"]
        .into_iter()
        .find(|s| name.ends_with(&format!("-{s}.txt")))
        .map(set_of);
    let key = if name.starts_with("oracle-verify-") {
        let first = rs.remove(0);
        assert_eq!(first[0], "key", "{name} starts with its key");
        Some(hex(&first[1]))
    } else {
        None
    };
    let mut failures = Vec::new();
    let cases = rs.len();
    for f in rs {
        let case = Case {
            f,
            set,
            key: key.clone(),
        };
        if let Some(why) = check(&case) {
            failures.push(format!("{name} {}: {why}", case.f[0]));
        }
    }
    (cases, failures)
}

#[test]
fn every_vector_of_the_lean_spec() {
    let dir = Path::new(VECTORS);
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .expect("the vector directory")
        .map(|e| {
            e.expect("an entry")
                .file_name()
                .into_string()
                .expect("UTF-8")
        })
        .filter(|n| Path::new(n).extension().is_some_and(|e| e == "txt"))
        .collect();
    names.sort();
    let suites: BTreeMap<String, (usize, Check)> = suites::all().into_iter().collect();
    assert_eq!(
        names,
        suites.keys().cloned().collect::<Vec<_>>(),
        "the vector files are those the Lean runner reads"
    );
    let results: Vec<(String, usize, usize, Vec<String>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = suites
            .iter()
            .map(|(name, &(expected, check))| {
                scope.spawn(move || {
                    let (cases, failures) = run_file(dir, name, check);
                    (name.clone(), expected, cases, failures)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("a vector file's thread"))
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
        problems.extend(failures.into_iter().take(10));
    }
    println!("{total} cases in {} files", names.len());
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn official_vector_sets() {
    let dir = Path::new(VECTORS_FULL);
    if !dir.is_dir() {
        assert!(
            std::env::var_os(REQUIRE_FULL).is_none(),
            "{REQUIRE_FULL} is set and {} is missing",
            dir.display()
        );
        println!(
            "skipped: {} is missing; `cargo xtask libs ml-dsa official <download dir>` writes and \
             runs it",
            dir.display()
        );
        return;
    }
    official::run_all(dir);
}
