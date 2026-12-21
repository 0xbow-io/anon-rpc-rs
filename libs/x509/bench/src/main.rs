mod chains;
mod counting;

use std::hint::black_box;
use std::time::{Duration, Instant};

use chains::{Chain, NOW_UNIX};
use rustls_pki_types::{
    AlgorithmIdentifier, CertificateDer, InvalidSignature, ServerName,
    SignatureVerificationAlgorithm, TrustAnchor as WebpkiAnchor, UnixTime, alg_id,
};
use webpki::{EndEntityCert, KeyUsage};
use x509_verify::DateTime;
use x509_verify::cert::Certificate;
use x509_verify::generic;
use x509_verify::path::{Parsed, ReferenceId, TrustAnchor, check_end_entity, verify_server};
use x509_verify::signature::{PublicKey, Scheme, Verifier, verify_signature};
use x509_verify_rustls::AwsLcRs;

const USAGE: &str = "usage: ops <ours|webpki> \
    <decode|verify|der|names|path|signature>-<p256|ed25519|rsa2048> <iterations>";
const NAME: &str = "www.example.com";
const NOW: DateTime = DateTime {
    year: 2026,
    month: 12,
    day: 8,
    hour: 12,
    minute: 0,
    second: 0,
};

fn chain(name: &str) -> Option<&'static Chain> {
    match name {
        "p256" => Some(&chains::P256),
        "ed25519" => Some(&chains::ED25519),
        "rsa2048" => Some(&chains::RSA2048),
        _ => None,
    }
}

struct Accept;

impl Verifier for Accept {
    fn verify(&self, _: Scheme, _: &[u8], _: &[u8], _: &[u8]) -> bool {
        true
    }
}

/// Accepts every signature of one key and signature algorithm pair, so webpki's `path` op counts
/// its decode and path work without the signatures, as `Accept` does for ours.
#[derive(Debug)]
struct AcceptAlg(AlgorithmIdentifier, AlgorithmIdentifier);

impl SignatureVerificationAlgorithm for AcceptAlg {
    fn verify_signature(&self, _: &[u8], _: &[u8], _: &[u8]) -> Result<(), InvalidSignature> {
        Ok(())
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        self.0
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        self.1
    }
}

static ACCEPT_ALGS: [&dyn SignatureVerificationAlgorithm; 3] = [
    &AcceptAlg(alg_id::ECDSA_P256, alg_id::ECDSA_SHA256),
    &AcceptAlg(alg_id::ED25519, alg_id::ED25519),
    &AcceptAlg(alg_id::RSA_ENCRYPTION, alg_id::RSA_PKCS1_SHA256),
];

fn verify_with<V: Verifier>(
    verifier: &V,
    anchors: &[TrustAnchor<'_>],
    end_entity: &[u8],
    intermediates: &[&[u8]],
) {
    let reference = ReferenceId::Dns(NAME.as_bytes());
    verify_server(
        verifier,
        anchors,
        black_box(end_entity),
        black_box(intermediates),
        NOW,
        reference,
    )
    .expect("verifies");
}

fn ours(op: &str, der: &[Vec<u8>; 3], iterations: u64) -> Option<()> {
    let [end_entity, intermediate, root] = der;
    let root = Certificate::decode(root).expect("the root decodes");
    let anchors = [TrustAnchor::from_certificate(&root).expect("the root is an anchor")];
    let intermediates = [intermediate.as_slice()];
    let ee = Parsed::decode(end_entity).expect("the end entity decodes");
    let issuer = Parsed::decode(intermediate).expect("the intermediate decodes");
    let key = PublicKey::decode(&issuer.cert.tbs.spki).expect("the intermediate's key decodes");
    for _ in 0..iterations {
        match op {
            "decode" => {
                black_box(Parsed::decode(black_box(end_entity)).expect("decodes"));
            }
            "verify" => verify_with(&AwsLcRs, &anchors, end_entity, &intermediates),
            "der" => generic::decode(black_box(end_entity)).expect("decodes"),
            "names" => {
                let ee = black_box(&ee);
                assert!(
                    ee.cert
                        .tbs
                        .issuer
                        .matches(&black_box(&issuer).cert.tbs.subject)
                );
                check_end_entity(ee, ReferenceId::Dns(NAME.as_bytes())).expect("matches");
            }
            "path" => verify_with(&Accept, &anchors, end_entity, &intermediates),
            "signature" => {
                let c = &black_box(&ee).cert;
                verify_signature(
                    &Accept,
                    black_box(&key),
                    &c.signature_algorithm,
                    c.tbs.encoding,
                    &c.signature_value,
                )
                .expect("dispatches");
            }
            _ => return None,
        }
    }
    Some(())
}

fn webpki(op: &str, der: &[Vec<u8>; 3], iterations: u64) -> Option<()> {
    let [end_entity, intermediate, root] = der;
    let root = CertificateDer::from(root.as_slice());
    let anchors: [WebpkiAnchor<'_>; 1] =
        [webpki::anchor_from_trusted_cert(&root).expect("the root is an anchor")];
    let intermediates = [CertificateDer::from(intermediate.as_slice())];
    let time = UnixTime::since_unix_epoch(Duration::from_secs(NOW_UNIX));
    let name = ServerName::try_from(NAME).expect("a DNS name");
    for _ in 0..iterations {
        let leaf = CertificateDer::from(black_box(end_entity.as_slice()));
        match op {
            "decode" => {
                black_box(EndEntityCert::try_from(&leaf).expect("decodes"));
            }
            "verify" | "path" => {
                let algs = if op == "path" {
                    &ACCEPT_ALGS[..]
                } else {
                    webpki::ALL_VERIFICATION_ALGS
                };
                let ee = EndEntityCert::try_from(&leaf).expect("decodes");
                ee.verify_for_usage(
                    algs,
                    &anchors,
                    black_box(&intermediates),
                    time,
                    KeyUsage::server_auth(),
                    None,
                    None,
                )
                .expect("verifies");
                ee.verify_is_valid_for_subject_name(&name)
                    .expect("valid for the name");
            }
            _ => return None,
        }
    }
    Some(())
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [imp, op, iterations] = args.as_slice() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let (Ok(iterations), Some((kind, Some(chain)))) = (
        iterations.parse::<u64>(),
        op.split_once('-').map(|(kind, name)| (kind, chain(name))),
    ) else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let der = chains::der(chain);
    #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
    let start = Instant::now();
    let (ran, allocations, bytes) = counting::count(|| match imp.as_str() {
        "ours" => ours(kind, &der, iterations),
        "webpki" => webpki(kind, &der, iterations),
        _ => None,
    });
    let elapsed = start.elapsed().as_nanos();
    if ran.is_none() {
        eprintln!("ops: {imp} has no operation {op}");
        return std::process::ExitCode::FAILURE;
    }
    let per_op = |total: u128| total / u128::from(iterations.max(1));
    println!("wall_ns_per_op {}", per_op(elapsed));
    println!("heap_allocations {allocations}");
    println!("heap_bytes {bytes}");
    std::process::ExitCode::SUCCESS
}
