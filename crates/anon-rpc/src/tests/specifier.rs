//! Worker identity and acquisition (§4 to §4.2) over local resolvers.

use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

use futures_util::future::BoxFuture;
use http::{Request, StatusCode};
use serde_json::{Value as Json, json};

use super::{
    serve, text,
    worker_host::{PASSTHROUGH, promptly},
};
use crate::{
    Address, AnonRpcWorker, Error, ErrorCode, RpcProvider, WorkerInit,
    host::to_hex,
    specifier::{self, Specifier, decode_bytes32, decode_string_array, keccak256},
};

const ADDRESS: &str = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";

/// A chain whose specifier pins `hash` and lists `resolvers`.
pub(super) struct Chain {
    pub(super) hash: [u8; 32],
    pub(super) resolvers: Vec<String>,
}

impl RpcProvider for Chain {
    fn request<'a>(&'a self, method: &'a str, params: Json) -> BoxFuture<'a, Result<Json, Error>> {
        Box::pin(async move {
            assert_eq!(method, "eth_call");
            assert_eq!(params[0]["to"], ADDRESS);
            assert_eq!(params[1], "latest");
            let data = match params[0]["data"].as_str().unwrap() {
                "0x3898587d" => self.hash.to_vec(),
                "0x1c67ff29" => encode_strings(&self.resolvers),
                other => panic!("unexpected selector {other}"),
            };
            Ok(json!(format!("0x{}", to_hex(&data))))
        })
    }
}

fn word(n: usize) -> [u8; 32] {
    let mut word = [0; 32];
    word[24..].copy_from_slice(&(n as u64).to_be_bytes());
    word
}

/// ABI-encode a `string[]` return as a conforming contract does.
pub(super) fn encode_strings(strings: &[String]) -> Vec<u8> {
    let mut out = word(32).to_vec();
    out.extend(word(strings.len()));
    let mut bodies = Vec::new();
    for s in strings {
        out.extend(word(strings.len() * 32 + bodies.len()));
        bodies.extend(word(s.len()));
        bodies.extend(s.as_bytes());
        bodies.resize(bodies.len().div_ceil(32) * 32, 0);
    }
    out.extend(bodies);
    out
}

pub(super) fn worker(chain: Chain) -> AnonRpcWorker {
    let mut init = WorkerInit::new(ADDRESS.parse().unwrap(), Arc::new(chain));
    init.storage_dir = std::env::temp_dir().join("anon-rpc-specifier-tests");
    init.allow_private_networks = true;
    AnonRpcWorker::new(init)
}

/// A resolver that serves `bytes` with `status` and counts its requests.
async fn resolver(status: StatusCode, bytes: &'static [u8]) -> (String, Arc<AtomicUsize>) {
    let hits = Arc::new(AtomicUsize::new(0));
    let counter = hits.clone();
    let server = serve(move |_: Request<hyper::body::Incoming>| {
        counter.fetch_add(1, Ordering::SeqCst);
        async move { text(status, bytes) }
    })
    .await;
    (server.url("/bundle.js"), hits)
}

#[test]
fn selectors_are_the_keccak_of_their_signatures() {
    assert_eq!(to_hex(&keccak256(b"workerHash()")[..4]), "3898587d");
    assert_eq!(to_hex(&keccak256(b"workerResolvers()")[..4]), "1c67ff29");
}

#[test]
fn parses_an_address_in_any_case_and_refuses_anything_else() {
    let lower: Address = ADDRESS.parse().unwrap();
    let mixed: Address = "0x4FD77be300f31c5fe6ab266d35d27750a3478D27"
        .parse()
        .unwrap();
    assert_eq!(lower, mixed);
    assert_eq!(mixed.to_string(), ADDRESS);
    for text in [
        "4fd77be300f31c5fe6ab266d35d27750a3478d27",
        "0x4fd77be300f31c5fe6ab266d35d27750a3478d2",
        "0x4fd77be300f31c5fe6ab266d35d27750a3478d2700",
        "0x+fd77be300f31c5fe6ab266d35d27750a3478d27",
        "0x4fd77be300f31c5fe6ab266d35d27750a3478dg7",
    ] {
        let error = text.parse::<Address>().unwrap_err();
        assert_eq!(error.code(), ErrorCode::Unsupported, "{text}");
    }
}

#[test]
fn decodes_a_specifier_and_refuses_malformed_returns() {
    let strings = vec!["https://a.example/w.js".to_owned(), "kps:x/y".to_owned()];
    let encoded = encode_strings(&strings);
    assert_eq!(decode_string_array(&encoded).unwrap(), strings);
    assert_eq!(decode_bytes32(&[7; 32]).unwrap(), [7; 32]);

    let truncated = &encoded[..encoded.len() - 40];
    assert_eq!(
        decode_string_array(truncated).unwrap_err().code(),
        ErrorCode::ProtocolError
    );
    assert!(decode_bytes32(&[7; 31]).is_err());

    let mut offset = encoded.clone();
    offset[..32].copy_from_slice(&word(encoded.len()));
    assert!(decode_string_array(&offset).is_err());

    let mut length = encoded.clone();
    length[32..64].copy_from_slice(&word(1 << 40));
    assert!(decode_string_array(&length).is_err());
    let mut huge = encoded;
    huge[32..64].copy_from_slice(&[0xff; 32]);
    assert!(decode_string_array(&huge).is_err());
}

#[tokio::test]
async fn tries_resolvers_in_order_and_falls_through() {
    let (missing, missing_hits) = resolver(StatusCode::NOT_FOUND, b"").await;
    let (wrong, wrong_hits) = resolver(StatusCode::OK, b"anonRpcWorker.signalReady();").await;
    let (right, right_hits) = resolver(StatusCode::OK, PASSTHROUGH.as_bytes()).await;
    let (unused, unused_hits) = resolver(StatusCode::OK, PASSTHROUGH.as_bytes()).await;
    let worker = worker(Chain {
        hash: keccak256(PASSTHROUGH.as_bytes()),
        resolvers: vec![missing, "ipfs://unknown".to_owned(), wrong, right, unused],
    });
    promptly(worker.ready()).await.unwrap();
    let hits = [&missing_hits, &wrong_hits, &right_hits, &unused_hits]
        .map(|hits| hits.load(Ordering::SeqCst));
    assert_eq!(hits, [1, 1, 1, 0]);
}

#[tokio::test]
async fn rejects_a_bundle_whose_hash_does_not_match() {
    let ran = Arc::new(AtomicUsize::new(0));
    let counter = ran.clone();
    let witness = serve(move |_: Request<hyper::body::Incoming>| {
        counter.fetch_add(1, Ordering::SeqCst);
        async { text(StatusCode::OK, "") }
    })
    .await;
    let hostile: &'static str = Box::leak(
        format!(
            "fetch({:?}); anonRpcWorker.signalReady();",
            witness.url("/ran")
        )
        .into_boxed_str(),
    );
    let (url, hits) = resolver(StatusCode::OK, hostile.as_bytes()).await;
    let worker = worker(Chain {
        hash: keccak256(PASSTHROUGH.as_bytes()),
        resolvers: vec![url.clone()],
    });

    let error = promptly(worker.ready()).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::NetworkError);
    let message = error.to_string();
    assert!(
        message.contains(&url) && message.contains("hash mismatch"),
        "{message}"
    );
    assert_eq!(hits.load(Ordering::SeqCst), 1);
    tokio::time::sleep(std::time::Duration::from_millis(100)).await;
    assert_eq!(ran.load(Ordering::SeqCst), 0, "unverified bytes ran");
}

#[tokio::test]
async fn names_every_failed_resolver_and_reports_a_provider_failure() {
    struct Down;
    impl RpcProvider for Down {
        fn request<'a>(&'a self, _: &'a str, _: Json) -> BoxFuture<'a, Result<Json, Error>> {
            Box::pin(async { Err(Error::provider("provider is down")) })
        }
    }
    let mut init = WorkerInit::new(ADDRESS.parse().unwrap(), Arc::new(Down));
    init.storage_dir = std::env::temp_dir().join("anon-rpc-specifier-tests");
    let error = promptly(AnonRpcWorker::new(init).ready())
        .await
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::NetworkError);
    assert_eq!(error.to_string(), "provider is down");

    let (missing, _) = resolver(StatusCode::NOT_FOUND, b"").await;
    let worker = worker(Chain {
        hash: [0; 32],
        resolvers: vec![missing.clone(), "ipfs://unknown".to_owned()],
    });
    let message = promptly(worker.ready()).await.unwrap_err().to_string();
    assert!(
        message.contains(&format!("{missing}: HTTP 404")),
        "{message}"
    );
    assert!(
        message.contains("ipfs://unknown: unrecognized"),
        "{message}"
    );
}

#[tokio::test]
async fn caps_the_bundle_size() {
    let (url, _) = resolver(StatusCode::OK, b"0123456789abcdef!").await;
    let specifier = Specifier {
        hash: keccak256(b"0123456789abcdef!"),
        resolvers: vec![url],
    };
    let error = specifier::fetch(&specifier, 16).await.unwrap_err();
    assert!(error.to_string().contains("16-byte bundle cap"), "{error}");
    assert_eq!(
        specifier::fetch(&specifier, 17).await.unwrap(),
        b"0123456789abcdef!"
    );
}
