use std::fmt::Write as _;
use std::time::Duration;

use rustls_pki_types::{CertificateDer, ServerName, UnixTime};
use webpki::{EndEntityCert, KeyUsage};
use x509_verify::cert::Certificate;
use x509_verify::der::DerError;
use x509_verify::path::{ReferenceId, TrustAnchor, verify_server};
use x509_verify::signature::{Scheme, Verifier};
use x509_verify::{DateTime, Error};
use x509_verify_rustls::AwsLcRs;

use crate::build::{self, DNS_NAMES, IP, NOW_UNIX, Profile};
use crate::input::Input;

const NOW: DateTime = DateTime {
    year: 2026,
    month: 6,
    day: 1,
    hour: 0,
    minute: 0,
    second: 0,
};
const LEAF: usize = 4;
const MAX_INTERMEDIATES: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    EndEntityKeyUsage,
    IssuerKeyUsage,
    NameMatching,
    ExplicitDefault,
    AnchorDecoding,
}

pub const CLASSES: [Class; 5] = [
    Class::EndEntityKeyUsage,
    Class::IssuerKeyUsage,
    Class::NameMatching,
    Class::ExplicitDefault,
    Class::AnchorDecoding,
];

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub inputs: u64,
    pub mutated: u64,
    pub both_accept: u64,
    pub both_refuse: u64,
    pub classes: [u64; CLASSES.len()],
    pub canary_armed: u64,
    pub canary_fired: u64,
    pub digest: u64,
}

struct AcceptAll;

impl Verifier for AcceptAll {
    fn verify(&self, _: Scheme, _: &[u8], _: &[u8], _: &[u8]) -> bool {
        true
    }
}

pub fn digest(mut h: u64, bytes: &[u8]) -> u64 {
    for b in bytes {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

pub const DIGEST_START: u64 = 0xcbf2_9ce4_8422_2325;

struct Chain {
    root: Vec<u8>,
    intermediates: Vec<Vec<u8>>,
    leaf: Vec<u8>,
    reference: String,
    profiles: Vec<Profile>,
    mutated: bool,
    mutation: Option<(usize, usize, u8)>,
}

fn generate(input: &mut Input<'_>) -> Chain {
    let n = input.below(MAX_INTERMEDIATES + 1);
    let positions: Vec<usize> = (0..=n).chain([LEAF]).collect();
    let profiles: Vec<Profile> = positions.iter().map(|_| Profile::read(input)).collect();
    let mut certs = Vec::new();
    for (k, &position) in positions.iter().enumerate() {
        let issuer = if k == 0 { 0 } else { k - 1 };
        let mut issuer_form = profiles[issuer].name_form;
        if input.byte() > 235 {
            issuer_form = (issuer_form + 1) % 4;
        }
        certs.push(build::certificate(
            position,
            positions[issuer],
            &profiles[k],
            issuer_form,
        ));
    }
    let mutated = input.byte() > 220;
    let mut mutation = None;
    if mutated {
        let c = input.below(certs.len());
        let at = (usize::from(input.byte()) << 8 | usize::from(input.byte())) % certs[c].len();
        let xor = input.byte() | 1;
        certs[c][at] ^= xor;
        mutation = Some((positions[c], at, xor));
    }
    let leaf = certs.pop().expect("a leaf");
    let root = certs.remove(0);
    let turn = input.below(certs.len().max(1)).min(certs.len());
    certs.rotate_left(turn);
    let pick = match input.byte() {
        b if b < 128 => usize::from(profiles[profiles.len() - 1].san),
        b => usize::from(b) % (DNS_NAMES.len() + 1),
    };
    let reference = match DNS_NAMES.get(pick) {
        Some(d) => (*d).to_owned(),
        None => IP.map(|b| b.to_string()).join("."),
    };
    Chain {
        root,
        intermediates: certs,
        leaf,
        reference,
        profiles,
        mutated,
        mutation,
    }
}

fn ours<V: Verifier>(verifier: &V, chain: &Chain) -> Result<(), Error> {
    let root = Certificate::decode(&chain.root)?;
    let anchors = [TrustAnchor::from_certificate(&root)?];
    let inters: Vec<&[u8]> = chain.intermediates.iter().map(Vec::as_slice).collect();
    let ip = IP.map(|b| b.to_string()).join(".");
    let reference = if chain.reference == ip {
        ReferenceId::Ip(&IP)
    } else {
        ReferenceId::Dns(chain.reference.as_bytes())
    };
    verify_server(verifier, &anchors, &chain.leaf, &inters, NOW, reference)
}

fn webpki_verdict(chain: &Chain) -> Result<(), String> {
    let root = CertificateDer::from(chain.root.as_slice());
    let anchor = webpki::anchor_from_trusted_cert(&root).map_err(|e| format!("{e:?}"))?;
    let leaf = CertificateDer::from(chain.leaf.as_slice());
    let ee = EndEntityCert::try_from(&leaf).map_err(|e| format!("{e:?}"))?;
    let inters: Vec<CertificateDer<'_>> = chain
        .intermediates
        .iter()
        .map(|c| CertificateDer::from(c.as_slice()))
        .collect();
    let time = UnixTime::since_unix_epoch(Duration::from_secs(NOW_UNIX));
    ee.verify_for_usage(
        webpki::ALL_VERIFICATION_ALGS,
        &[anchor],
        &inters,
        time,
        KeyUsage::server_auth(),
        None,
        None,
    )
    .map_err(|e| format!("{e:?}"))?;
    let name = ServerName::try_from(chain.reference.as_str()).map_err(|e| format!("{e:?}"))?;
    ee.verify_is_valid_for_subject_name(&name)
        .map_err(|e| format!("{e:?}"))
}

fn names_differ_in_encoding(chain: &Chain) -> bool {
    let all: Vec<&[u8]> = [chain.root.as_slice(), chain.leaf.as_slice()]
        .into_iter()
        .chain(chain.intermediates.iter().map(Vec::as_slice))
        .collect();
    let certs: Vec<Certificate<'_>> = all
        .iter()
        .filter_map(|c| Certificate::decode(c).ok())
        .collect();
    certs.iter().any(|child| {
        certs.iter().any(|parent| {
            child.tbs.issuer.encoding != parent.tbs.subject.encoding
                && child.tbs.issuer.matches(&parent.tbs.subject)
        })
    })
}

fn anchor_decodes(chain: &Chain) -> bool {
    Certificate::decode(&chain.root)
        .and_then(|c| TrustAnchor::from_certificate(&c).map(|_| ()))
        .is_ok()
}

fn classify(chain: &Chain, ours: Result<(), Error>, theirs: &Result<(), String>) -> Option<Class> {
    match (ours, theirs) {
        (Err(_), Ok(())) if !anchor_decodes(chain) => Some(Class::AnchorDecoding),
        (Err(Error::DigitalSignatureMissing), Ok(())) => Some(Class::EndEntityKeyUsage),
        (Err(Error::KeyCertSignMissing), Ok(())) => Some(Class::IssuerKeyUsage),
        (Err(Error::Der(DerError::ExplicitDefault)), Ok(())) => Some(Class::ExplicitDefault),
        (Ok(()), Err(e)) if e == "UnknownIssuer" && names_differ_in_encoding(chain) => {
            Some(Class::NameMatching)
        }
        _ => None,
    }
}

fn verdict_name(r: Result<(), Error>) -> String {
    match r {
        Ok(()) => "ok".to_owned(),
        Err(e) => match e.detail() {
            (Some(a), Some(b)) => format!("{}.{a}.{b}", e.name()),
            (Some(a), None) => format!("{}.{a}", e.name()),
            _ => e.name().to_owned(),
        },
    }
}

fn disagree(chain: &Chain, ours: Result<(), Error>, theirs: &Result<(), String>) -> bool {
    ours.is_ok() != theirs.is_ok() && classify(chain, ours, theirs).is_none()
}

fn self_test(chain: &Chain) {
    let refused: Result<(), String> = Err("refused".to_owned());
    assert!(
        disagree(chain, Ok(()), &refused),
        "comparator passes ok against a refusal"
    );
    assert!(
        !disagree(chain, Ok(()), &Ok(())),
        "comparator flags two accepts"
    );
}

fn hex_line(out: &mut String, key: &str, bytes: &[u8]) {
    out.push_str(key);
    out.push(' ');
    out.push_str(&ct_hex::encode(bytes, ct_hex::Case::Lower));
    out.push('\n');
}

pub fn presented(data: &[u8]) -> String {
    let chain = generate(&mut Input::new(data));
    let mut out = String::new();
    match chain.mutation {
        Some((c, at, xor)) => writeln!(out, "mutation {c} {at} {xor:02x}"),
        None => writeln!(out, "mutation none"),
    }
    .expect("writing to a String");
    writeln!(out, "reference {}", chain.reference).expect("writing to a String");
    hex_line(&mut out, "root", &chain.root);
    for i in &chain.intermediates {
        hex_line(&mut out, "intermediate", i);
    }
    hex_line(&mut out, "leaf", &chain.leaf);
    out
}

pub fn check(data: &[u8], counts: &mut Counts) {
    let mut input = Input::new(data);
    let chain = generate(&mut input);
    if counts.inputs == 0 {
        self_test(&chain);
    }
    let mine = ours(&AwsLcRs, &chain);
    let theirs = webpki_verdict(&chain);
    counts.inputs += 1;
    counts.mutated += u64::from(chain.mutated);
    counts.digest = digest(
        if counts.digest == 0 {
            DIGEST_START
        } else {
            counts.digest
        },
        format!(
            "{}|{}\n",
            verdict_name(mine),
            theirs.as_ref().map_or_else(String::as_str, |()| "ok")
        )
        .as_bytes(),
    );
    match (&mine, &theirs) {
        (Ok(()), Ok(())) => counts.both_accept += 1,
        (Err(_), Err(_)) => counts.both_refuse += 1,
        _ => match classify(&chain, mine, &theirs) {
            Some(c) => counts.classes[CLASSES.iter().position(|&k| k == c).expect("listed")] += 1,
            None => panic!(
                "x509-verify {} and rustls-webpki {:?} disagree on {:?} (profiles {:?}, mutation {:?})",
                verdict_name(mine),
                theirs,
                chain.reference,
                chain.profiles,
                chain.mutation
            ),
        },
    }
    if mine == Err(Error::BadSignature)
        && theirs.as_ref().err().map(String::as_str) == Some("InvalidSignatureForPublicKey")
    {
        let planted = ours(&AcceptAll, &chain);
        if planted.is_ok() {
            counts.canary_armed += 1;
            if disagree(&chain, planted, &theirs) {
                counts.canary_fired += 1;
            }
        }
    }
    assert_eq!(
        counts.canary_armed, counts.canary_fired,
        "the canary was armed and not caught"
    );
}
