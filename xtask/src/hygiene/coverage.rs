use std::collections::BTreeSet;

use super::{
    scope::{SHIPPED_CRATES, TOOL_CRATES},
    tree::Tree,
};

const CHECK: &str = "scan-coverage";

const TOOLING_DIRECTORIES: &[&str] = &["bench", "compare", "fuzz"];

const TOOLING: &[(&str, &str)] = &[
    ("bench/profile/kernels", "benchmarks"),
    ("bench/profile/kernels/calls", "benchmarks"),
    (
        "crates/anon-rpc/interop",
        "the worker's tests against hyper and rustls peers",
    ),
    ("crates/anon-rpc-tor-sim", "the simulator"),
    (
        "crates/anon-rpc-tor-sim/arti",
        "the simulator's Arti differentials and the kind vectors' generator",
    ),
    (
        "crates/anon-rpc-tor-wasm/interop",
        "the browser worker's burst seeds against rustls peers",
    ),
    (
        "crates/anon-rpc-tor-wasm/roots/oracle",
        "the Mozilla roots that the roots file must hold",
    ),
    (
        "crates/anon-rpc-tor/fuzz/oracle",
        "Arti's code that the fuzz targets compare against",
    ),
    (
        "crates/anon-rpc-wire/loom",
        "the loom models of the host module's request body",
    ),
    (
        "crates/anon-rpc-wire/loom/anon-rpc",
        "anon-rpc's body, error and value modules for the host loom models",
    ),
    (
        "crates/anon-rpc-wire/loom/channel",
        "the channel crate with loom's atomics for the host loom models",
    ),
    (
        "crates/anon-rpc-wire/loom/poll-loop",
        "the two poll-loop types that the host loom models name",
    ),
    ("libs/aead/lean/vectors/oracle", "a vector oracle"),
    ("libs/channel/loom", "the loom models of the channels"),
    (
        "libs/poll-loop/loom",
        "the loom models of the loop thread's start and the timer chunks",
    ),
    (
        "libs/json/fuzz/reference",
        "the serde build of json that the fuzz checks compare against",
    ),
    ("libs/keccak/crates/keccak-kmac-bench", "benchmarks"),
    ("libs/ml-dsa/lean/vectors/oracle", "a vector oracle"),
    ("libs/rsa/crates/rsa-bench-meter", "benchmarks"),
    ("libs/sha2/crates/sha2-hmac-bench", "benchmarks"),
    (
        "libs/tls/crates/tls-client-aws-lc",
        "the provider that the benchmarks and fuzz targets compare against",
    ),
    ("libs/tls/crates/tls-testkit", "test support"),
    ("libs/tls/lean/vectors/generator", "a vector generator"),
    (
        "libs/tls-stream/interop",
        "tls-stream's tests against rustls peers and oracles",
    ),
    ("libs/xwing-mlkem/crates/xwing-mlkem-bench", "benchmarks"),
    (
        "libs/xwing-mlkem/crates/xwing-mlkem-bench/wasm-fuel",
        "benchmarks",
    ),
];

struct Coverage<'a> {
    scanned: BTreeSet<&'a str>,
    exempt: Vec<&'a str>,
}

const NEGATIVE: &[&str] = &[
    "libs/scanned",
    "libs/exempt",
    "libs/both",
    "libs/neither",
    "libs/scanned/fuzz",
    "crates/anon-rpc/bench",
];

const NEGATIVE_EXPECTED: &[&str] = &[
    "libs/neither is neither scanned nor exempt",
    "libs/unscanned-gone is scanned but holds no package",
    "libs/both is both scanned and exempt",
    "libs/exempt-gone is exempt but holds no package",
];

pub(crate) fn self_test() -> Result<(), String> {
    let negative = Coverage {
        scanned: ["libs/scanned", "libs/both", "libs/unscanned-gone"].into(),
        exempt: vec!["libs/exempt", "libs/both", "libs/exempt-gone"],
    };
    let packages = NEGATIVE.iter().map(|path| (*path).to_owned()).collect();
    let found = negative.problems(&packages);
    if found != NEGATIVE_EXPECTED {
        return Err(format!(
            "{CHECK}-negative: the check found {found:?}, not {NEGATIVE_EXPECTED:?}"
        ));
    }
    Ok(())
}

pub(crate) fn check(tree: &Tree) -> Result<(), String> {
    let coverage = Coverage {
        scanned: SHIPPED_CRATES.iter().chain(TOOL_CRATES).copied().collect(),
        exempt: TOOLING.iter().map(|(directory, _)| *directory).collect(),
    };
    let problems = coverage.problems(&tree.packages);
    if problems.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{CHECK}: add each crate to SHIPPED_CRATES in xtask/src/hygiene/scope.rs, or to TOOLING \
         in xtask/src/hygiene/coverage.rs with its reason:\n  {}",
        problems.join("\n  ")
    ))
}

impl Coverage<'_> {
    fn problems(&self, packages: &BTreeSet<String>) -> Vec<String> {
        let uncovered = packages
            .iter()
            .filter(|package| {
                !self.scanned.contains(package.as_str())
                    && !self.exempt.contains(&package.as_str())
                    && !in_tooling_directory(package)
            })
            .map(|package| format!("{package} is neither scanned nor exempt"));
        let unscanned = self
            .scanned
            .iter()
            .filter(|scanned| !packages.contains(**scanned))
            .map(|scanned| format!("{scanned} is scanned but holds no package"));
        let stale = self.exempt.iter().filter_map(|entry| {
            if self.scanned.contains(entry) {
                Some(format!("{entry} is both scanned and exempt"))
            } else if packages.contains(*entry) {
                None
            } else {
                Some(format!("{entry} is exempt but holds no package"))
            }
        });
        uncovered.chain(unscanned).chain(stale).collect()
    }
}

fn in_tooling_directory(package: &str) -> bool {
    package
        .rsplit('/')
        .next()
        .is_some_and(|last| TOOLING_DIRECTORIES.contains(&last))
}
