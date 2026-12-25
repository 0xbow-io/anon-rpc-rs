mod support;

use std::collections::BTreeSet;
use std::sync::Arc;
use std::task::{Context, Poll};

use poll_loop::{ByteStream, Net, NetError, Runtime, RuntimeConfig};
use rustls::RootCertStore;
use rustls::pki_types::{CertificateDer, ServerName};
use support::block_on;
use tls_stream::{ROOTS_MAX, TlsConfig, TlsError, connect};

const MOZILLA: &[u8] = include_bytes!("../../crates/tls-stream/src/roots.der");
const MOZILLA_ROOTS: u32 = 112;

fn split(bundle: &[u8]) -> Vec<&[u8]> {
    let mut certificates = Vec::new();
    let mut rest = bundle;
    while !rest.is_empty() {
        assert_eq!(rest[0], 0x30, "each certificate is a SEQUENCE");
        let (length, header) = match rest[1] {
            short @ 0..0x80 => (usize::from(short), 2),
            0x82 => (usize::from(u16::from_be_bytes([rest[2], rest[3]])), 4),
            other => panic!("an unexpected length octet {other:#x}"),
        };
        let (certificate, after) = rest.split_at(header + length);
        certificates.push(certificate);
        rest = after;
    }
    certificates
}

fn anchor_key(subject: &[u8], spki: &[u8]) -> (Vec<u8>, Vec<u8>) {
    (subject.to_vec(), spki.to_vec())
}

#[test]
fn the_bundle_is_webpki_roots_1_0_12() {
    let config = TlsConfig::mozilla().expect("the Mozilla roots");
    assert_eq!(config.root_count(), MOZILLA_ROOTS);
    let certificates = split(MOZILLA);
    assert_eq!(certificates.len(), MOZILLA_ROOTS as usize);
    let mut store = RootCertStore::empty();
    for certificate in &certificates {
        store
            .add(CertificateDer::from(certificate.to_vec()))
            .expect("webpki takes the root");
    }
    let ours: BTreeSet<_> = store
        .roots
        .iter()
        .map(|anchor| anchor_key(&anchor.subject, &anchor.subject_public_key_info))
        .collect();
    let theirs: BTreeSet<_> = webpki_roots::TLS_SERVER_ROOTS
        .iter()
        .map(|anchor| anchor_key(&anchor.subject, &anchor.subject_public_key_info))
        .collect();
    assert_eq!(ours.len(), MOZILLA_ROOTS as usize);
    assert_eq!(ours, theirs);
}

#[test]
fn a_bundle_out_of_shape_is_refused() {
    let certificates = split(MOZILLA);
    let first = certificates[0];
    assert_eq!(
        TlsConfig::from_der_roots(first).map(|config| config.root_count()),
        Ok(1)
    );
    let refusals: [&[u8]; 4] = [
        &[],
        &first[..first.len() - 1],
        &[0x31, 0x00],
        &[0x30, 0x80, 0x00, 0x00],
    ];
    for bundle in refusals {
        assert_eq!(
            TlsConfig::from_der_roots(bundle).err(),
            Some(TlsError::Roots),
            "{:02x?}",
            &bundle[..bundle.len().min(4)]
        );
    }
    assert_eq!(
        TlsConfig::from_der_roots(&[0x30, 0x03, 0x02, 0x01, 0x00]).err(),
        Some(TlsError::Roots)
    );
    let repeats = ROOTS_MAX / MOZILLA_ROOTS;
    let at_most: Vec<u8> = MOZILLA.repeat(repeats as usize);
    assert_eq!(
        TlsConfig::from_der_roots(&at_most).map(|config| config.root_count()),
        Ok(repeats * MOZILLA_ROOTS)
    );
    let past: Vec<u8> = MOZILLA.repeat(repeats as usize + 1);
    assert_eq!(
        TlsConfig::from_der_roots(&past).err(),
        Some(TlsError::Roots)
    );
}

#[test]
fn added_roots_join_the_prepared_table_within_the_bound() {
    let certificates = split(MOZILLA);
    let count = |bundle: &[u8]| TlsConfig::mozilla_and(bundle).map(|config| config.root_count());
    assert_eq!(count(&[]), Ok(MOZILLA_ROOTS));
    assert_eq!(count(certificates[0]), Ok(MOZILLA_ROOTS + 1));
    let room = (ROOTS_MAX - MOZILLA_ROOTS) as usize;
    let filling: Vec<u8> = certificates.iter().cycle().take(room).copied().flatten().copied().collect();
    assert_eq!(count(&filling), Ok(ROOTS_MAX));
    let past: Vec<u8> = certificates.iter().cycle().take(room + 1).copied().flatten().copied().collect();
    assert_eq!(count(&past).err(), Some(TlsError::Roots));
    let first = certificates[0];
    assert_eq!(count(&first[..first.len() - 1]).err(), Some(TlsError::Roots));
    let config = TlsConfig::mozilla_and(first).expect("one added root");
    assert_eq!(config.roots().prepared_roots().len(), MOZILLA_ROOTS as usize);
    assert_eq!(config.roots().added_roots().len(), 1);
}

struct Refusing;

impl ByteStream for Refusing {
    fn poll_read(&mut self, _: &mut Context<'_>, _: &mut [u8]) -> Poll<Result<usize, NetError>> {
        Poll::Ready(Err(NetError::Reset))
    }

    fn poll_write(&mut self, _: &mut Context<'_>, _: &[u8]) -> Poll<Result<usize, NetError>> {
        Poll::Ready(Err(NetError::Reset))
    }

    fn poll_close(&mut self, _: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        Poll::Ready(Ok(()))
    }
}

const NAMES: &[(&str, bool)] = &[
    ("rpc.test", true),
    ("RPC.Test", true),
    ("a.b-c.d", true),
    ("trailing.dot.", true),
    ("localhost", true),
    ("xn--bcher-kva.test", true),
    ("127.0.0.1", true),
    ("::1", true),
    ("2001:db8::8a2e:370:7334", true),
    ("", false),
    (".", false),
    ("a..b", false),
    ("-a.test", false),
    ("a-.test", false),
    ("a b.test", false),
    ("\u{e9}.test", false),
    ("*.wild.test", false),
    ("[::1]", false),
    ("1.2.3", false),
    ("123", false),
    ("999.0.0.1", false),
    ("1.2.3.4.5", false),
    ("fe80::1%en0", false),
    ("under_score.test", true),
];

fn long_names() -> Vec<(String, bool)> {
    let label = "a".repeat(63);
    let at_max = format!("{label}.{label}.{label}.{}", "b".repeat(61));
    let past_max = format!("{at_max}c");
    vec![
        (format!("{}.test", "x".repeat(63)), true),
        (format!("{}.test", "x".repeat(64)), false),
        (at_max, true),
        (past_max, false),
    ]
}

fn ours(net: &Arc<dyn Net>, config: &Arc<TlsConfig>, name: &str) -> bool {
    let outcome = block_on(connect(config, name, Refusing, net)).err();
    match outcome {
        Some(TlsError::ServerName) => false,
        Some(TlsError::Net(NetError::Reset)) => true,
        other => panic!("{name:?}: {other:?}"),
    }
}

#[test]
fn server_names_follow_rustls() {
    let runtime = Runtime::start(RuntimeConfig {
        name: "tls-stream-names".to_owned(),
        storage_dir: None,
    })
    .expect("the loop starts");
    let net: Arc<dyn Net> = Arc::new(runtime.clone());
    let config = TlsConfig::mozilla().expect("the Mozilla roots");
    let mut names: Vec<(String, bool)> = NAMES
        .iter()
        .map(|(name, accepted)| ((*name).to_owned(), *accepted))
        .collect();
    names.extend(long_names());
    for (name, accepted) in &names {
        let decided = ours(&net, &config, name);
        let oracle = ServerName::try_from(name.as_str()).is_ok();
        assert_eq!(decided, *accepted, "{name:?}");
        assert_eq!(decided, oracle, "{name:?} as rustls decides it");
    }
    runtime.shutdown();
}
