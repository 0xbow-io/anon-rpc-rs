use std::cell::Cell;
use std::time::{Duration, Instant};

use x509_verify::DateTime;
use x509_verify::cert::Certificate;
use x509_verify::path::{MAX_PRESENTED_INTERMEDIATES, ReferenceId, TrustAnchor, verify_server};
use x509_verify::signature::{Scheme, Verifier};
use x509_verify_rustls::AwsLcRs;

use crate::build::{self, Profile};

const NOW: DateTime = DateTime {
    year: 2026,
    month: 6,
    day: 1,
    hour: 0,
    minute: 0,
    second: 0,
};
const INTERMEDIATE: usize = 1;
const LEAF: usize = 4;

struct Counting(Cell<usize>);

impl Verifier for Counting {
    fn verify(&self, scheme: Scheme, key: &[u8], message: &[u8], signature: &[u8]) -> bool {
        self.0.set(self.0.get() + 1);
        AwsLcRs.verify(scheme, key, message, signature)
    }
}

pub struct Worst {
    pub name: &'static str,
    pub verdict: String,
    pub elapsed: Duration,
    pub signatures: usize,
}

fn self_issued(count: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for validity in [0, 3] {
        for name_form in [0, 1] {
            for key_usage in [0, 1] {
                for ext_key_usage in [0, 1] {
                    let p = Profile {
                        name_form,
                        validity,
                        key_usage,
                        ext_key_usage,
                        ..Profile::default()
                    };
                    out.push(build::certificate(INTERMEDIATE, INTERMEDIATE, &p, 0));
                }
            }
        }
    }
    assert!(out.len() >= count, "enough distinct profiles");
    out.truncate(count);
    out
}

fn time(name: &'static str, root: &[u8], intermediates: &[Vec<u8>], leaf: &[u8]) -> Worst {
    let root = Certificate::decode(root).expect("the root decodes");
    let anchors = [TrustAnchor::from_certificate(&root).expect("an anchor")];
    let refs: Vec<&[u8]> = intermediates.iter().map(Vec::as_slice).collect();
    let verifier = Counting(Cell::new(0));
    #[expect(clippy::disallowed_methods, reason = "the search times the input")]
    let started = Instant::now();
    let verdict = verify_server(
        &verifier,
        &anchors,
        leaf,
        &refs,
        NOW,
        ReferenceId::Dns(b"example.org"),
    );
    Worst {
        name,
        verdict: verdict.map_or_else(|e| e.name().to_owned(), |()| "ok".to_owned()),
        elapsed: started.elapsed(),
        signatures: verifier.0.get(),
    }
}

pub fn worst_cases() -> [Worst; 2] {
    let root = build::certificate(0, 0, &Profile::default(), 0);
    let leaf = build::certificate(LEAF, INTERMEDIATE, &Profile::default(), 0);
    let unrooted = self_issued(MAX_PRESENTED_INTERMEDIATES);
    let mut rooted = self_issued(MAX_PRESENTED_INTERMEDIATES - 1);
    rooted.push(build::certificate(INTERMEDIATE, 0, &Profile::default(), 0));
    [
        time("search nodes", &root, &unrooted, &leaf),
        time("candidate paths", &root, &rooted, &leaf),
    ]
}
