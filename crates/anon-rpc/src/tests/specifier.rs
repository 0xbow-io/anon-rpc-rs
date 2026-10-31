//! Worker identity and acquisition (§4 to §4.2) over local resolvers.

use std::{
    io::Write as _,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
};

use futures_util::future::BoxFuture;
use http::{Request, StatusCode};
use serde_json::{Value as Json, json};

use super::{
    kps::kps_server,
    serve, text,
    worker_host::{PASSTHROUGH, promptly},
};
use crate::{
    Address, AnonRpcWorker, Error, ErrorCode, HttpRpcProvider, RpcProvider, WorkerInit,
    host::{hex, to_hex},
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

/// A provider that answers `eth_chainId` with `chain_id`, records each method
/// it is asked for, and fails any `eth_call`.
struct OnChain {
    chain_id: Json,
    methods: std::sync::Mutex<Vec<String>>,
}

impl RpcProvider for OnChain {
    fn request<'a>(&'a self, method: &'a str, params: Json) -> BoxFuture<'a, Result<Json, Error>> {
        Box::pin(async move {
            self.methods.lock().unwrap().push(method.to_owned());
            match method {
                "eth_chainId" => {
                    assert_eq!(params, json!([]));
                    Ok(self.chain_id.clone())
                }
                _ => Err(Error::provider("stop after the chain check")),
            }
        })
    }
}

fn on_chain(chain_id: Json) -> Arc<OnChain> {
    Arc::new(OnChain {
        chain_id,
        methods: std::sync::Mutex::default(),
    })
}

#[tokio::test]
async fn checks_the_specifier_chain_before_reading_it() {
    // The right chain: the check passes and the specifier read follows.
    let sepolia = on_chain(json!("0xaa36a7"));
    let mut init = WorkerInit::new(ADDRESS.parse().unwrap(), sepolia.clone());
    init.specifier_chain_id = Some(11_155_111);
    init.storage_dir = std::env::temp_dir().join("anon-rpc-specifier-tests");
    let error = promptly(AnonRpcWorker::new(init).ready())
        .await
        .unwrap_err();
    assert_eq!(error.to_string(), "stop after the chain check");
    assert_eq!(
        *sepolia.methods.lock().unwrap(),
        ["eth_chainId", "eth_call"]
    );

    // Another chain: refused, and the specifier is never read.
    let mainnet = on_chain(json!("0x1"));
    let mut init = WorkerInit::new(ADDRESS.parse().unwrap(), mainnet.clone());
    init.specifier_chain_id = Some(11_155_111);
    init.storage_dir = std::env::temp_dir().join("anon-rpc-specifier-tests");
    let error = promptly(AnonRpcWorker::new(init).ready())
        .await
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::ProtocolError);
    assert_eq!(
        error.to_string(),
        "the bootstrap RPC is on chain 1, but the specifier is published on chain 11155111"
    );
    assert_eq!(*mainnet.methods.lock().unwrap(), ["eth_chainId"]);

    // Unset: no chain id is asked for.
    let unchecked = on_chain(json!("0x1"));
    let mut init = WorkerInit::new(ADDRESS.parse().unwrap(), unchecked.clone());
    init.storage_dir = std::env::temp_dir().join("anon-rpc-specifier-tests");
    promptly(AnonRpcWorker::new(init).ready())
        .await
        .unwrap_err();
    assert_eq!(*unchecked.methods.lock().unwrap(), ["eth_call"]);
}

#[tokio::test]
async fn refuses_a_chain_id_that_is_not_a_quantity() {
    for answer in [
        json!("0x01"),
        json!("0x"),
        json!("1"),
        json!("0x+1"),
        json!("0xzz"),
        json!(1),
        json!(null),
    ] {
        let error = specifier::check_chain(on_chain(answer.clone()).as_ref(), 1)
            .await
            .unwrap_err();
        assert_eq!(error.code(), ErrorCode::ProtocolError, "{answer}");
    }
    let zero = specifier::check_chain(on_chain(json!("0x0")).as_ref(), 0)
        .await
        .unwrap_err();
    assert_eq!(zero.code(), ErrorCode::Unsupported);
    specifier::check_chain(on_chain(json!("0x1")).as_ref(), 1)
        .await
        .unwrap();
    specifier::check_chain(on_chain(json!("0xaa36a7")).as_ref(), 11_155_111)
        .await
        .unwrap();
}

#[tokio::test]
async fn refuses_a_specifier_that_pins_another_hash_before_fetching() {
    let (url, hits) = resolver(StatusCode::OK, PASSTHROUGH.as_bytes()).await;
    let chain = Arc::new(Chain {
        hash: keccak256(PASSTHROUGH.as_bytes()),
        resolvers: vec![url],
    });
    let start = |expected: [u8; 32]| {
        let mut init = WorkerInit::new(ADDRESS.parse().unwrap(), chain.clone());
        init.expected_worker_hash = Some(expected);
        init.storage_dir = std::env::temp_dir().join("anon-rpc-specifier-tests");
        AnonRpcWorker::new(init)
    };

    let error = promptly(start([0xab; 32]).ready()).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::ProtocolError);
    assert_eq!(
        error.to_string(),
        format!(
            "the specifier pins bundle 0x{}, but this host expects 0x{}",
            to_hex(&keccak256(PASSTHROUGH.as_bytes())),
            "ab".repeat(32)
        )
    );
    assert_eq!(hits.load(Ordering::SeqCst), 0, "no bundle is fetched");

    promptly(start(keccak256(PASSTHROUGH.as_bytes())).ready())
        .await
        .unwrap();
    assert_eq!(hits.load(Ordering::SeqCst), 1);
}

#[test]
fn parses_a_worker_hash_in_either_case_and_refuses_anything_else() {
    let hash = [0xab; 32];
    assert_eq!(
        specifier::parse_hash(&format!("0x{}", "ab".repeat(32))),
        Some(hash)
    );
    assert_eq!(
        specifier::parse_hash(&format!("0x{}", "AB".repeat(32))),
        Some(hash)
    );
    for text in [
        String::new(),
        "0x".to_owned(),
        "ab".repeat(32),
        format!("0x{}", "ab".repeat(31)),
        format!("0x{}", "ab".repeat(33)),
        format!("0x{}", "zz".repeat(32)),
        format!("0X{}", "ab".repeat(32)),
    ] {
        assert_eq!(specifier::parse_hash(&text), None, "{text}");
    }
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

/// A §4.2 server that checks each request and answers it with `response`.
fn kps_resolver(response: Vec<u8>) -> String {
    let response = Arc::new(response);
    let server = kps_server(move |connection: quinn::Connection| {
        let response = response.clone();
        async move {
            while let Ok((mut send, mut recv)) = connection.accept_bi().await {
                let request = recv.read_to_end(1 << 16).await.unwrap();
                let request = String::from_utf8(request).unwrap();
                assert!(request.starts_with("GET /keccak/w.js HTTP/1.1\r\nHost: u"));
                assert!(request.contains("\r\nAccept-Encoding: gzip, deflate\r\n\r\n"));
                send.write_all(&response).await.unwrap();
                send.finish().unwrap();
                let _ = send.stopped().await;
            }
        }
    });
    format!("kps:{}/keccak/w.js", server.addr)
}

fn gzip(bytes: &[u8]) -> Vec<u8> {
    let mut encoder = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::default());
    encoder.write_all(bytes).unwrap();
    encoder.finish().unwrap()
}

#[tokio::test]
async fn fetches_over_kps_under_the_strict_profile() {
    let bundle = b"anonRpcWorker.signalReady();".to_vec();
    let fetch = |response: Vec<u8>, cap: usize| {
        let bundle = bundle.clone();
        async move {
            let specifier = Specifier {
                hash: keccak256(&bundle),
                resolvers: vec![kps_resolver(response)],
            };
            specifier::fetch(&specifier, cap).await
        }
    };
    let ok = |head: &str, body: &[u8]| {
        let mut response = format!("HTTP/1.1 200 OK\r\n{head}\r\n").into_bytes();
        response.extend_from_slice(body);
        response
    };

    assert_eq!(
        fetch(ok("Content-Length: 28\r\n", &bundle), 1024)
            .await
            .unwrap(),
        bundle
    );
    assert_eq!(
        fetch(ok("Content-Encoding: gzip\r\n", &gzip(&bundle)), 1024)
            .await
            .unwrap(),
        bundle
    );

    let failures = [
        (
            b"HTTP/1.1 200 OK\r\nno terminator".to_vec(),
            "no header terminator",
        ),
        (b"HTTP/1.0 200 OK\r\n\r\n".to_vec(), "malformed status line"),
        (ok("bad header line\r\n", &bundle), "malformed header line"),
        (b"HTTP/1.1 404 Not Found\r\n\r\n".to_vec(), "HTTP 404"),
        (
            b"HTTP/1.1 302 Found\r\nLocation: /elsewhere\r\n\r\n".to_vec(),
            "HTTP 302",
        ),
        (
            ok("Transfer-Encoding: chunked\r\n", &bundle),
            "Transfer-Encoding",
        ),
        (
            ok("Content-Encoding: br\r\n", &bundle),
            "unadvertised Content-Encoding: br",
        ),
        (
            ok("Content-Encoding: gzip, deflate\r\n", &gzip(&bundle)),
            "unadvertised Content-Encoding: gzip, deflate",
        ),
    ];
    for (response, reason) in failures {
        let message = fetch(response, 1024).await.unwrap_err().to_string();
        assert!(message.contains(reason), "{reason}: {message}");
    }

    let big = vec![b'x'; 4096];
    let message = fetch(ok("Content-Encoding: gzip\r\n", &gzip(&big)), 1024)
        .await
        .unwrap_err()
        .to_string();
    assert!(
        message.contains("decoded body exceeds the 1024-byte"),
        "{message}"
    );
    let message = fetch(ok("", &big), 1024).await.unwrap_err().to_string();
    assert!(message.contains("1024-byte bundle cap"), "{message}");
}

#[tokio::test]
#[ignore = "uses mainnet and the tor-js worker's KPS resolver"]
async fn the_tor_js_bundle_from_its_kps_resolver_matches_its_hash() {
    let provider = HttpRpcProvider::new("https://ethereum-rpc.publicnode.com");
    let address = "0x700dA3193D35fA54Cd3fBf29B66f2a2A0385659e"
        .parse()
        .unwrap();
    let mut pinned = specifier::read(&provider, &address).await.unwrap();
    pinned
        .resolvers
        .retain(|resolver| resolver.starts_with("kps:"));
    assert!(!pinned.resolvers.is_empty(), "no kps: resolver");
    let bytes = specifier::fetch(&pinned, specifier::MAX_BUNDLE_BYTES)
        .await
        .unwrap();
    assert_eq!(keccak256(&bytes), pinned.hash);
}

const SPECIFIER_CHECKS: &str = include_str!("fixtures/specifier-checks.json");

/// The shared cases of §4 checks and reads, which harness-core runs too.
#[tokio::test]
async fn specifier_checks_match_the_shared_cases() {
    let fixture: Json = serde_json::from_str(SPECIFIER_CHECKS).unwrap();
    let cases = |name: &str| {
        let cases = fixture[name].as_array().unwrap().clone();
        assert!(!cases.is_empty(), "{name}");
        println!("specifier-checks.json {name}: {} cases", cases.len());
        cases
    };
    let refused = |result: Result<(), Error>, case: &Json| match result {
        Ok(()) => assert_eq!(case["ok"], true, "{case}"),
        Err(error) => {
            assert_eq!(case["ok"], false, "{case}");
            assert_eq!(error.code(), ErrorCode::Unsupported, "{case}");
        }
    };
    for case in cases("addresses") {
        refused(
            case["value"].as_str().unwrap().parse::<Address>().map(drop),
            &case,
        );
    }
    for case in cases("workerHashes") {
        let parsed = specifier::parse_hash(case["value"].as_str().unwrap());
        assert_eq!(parsed.is_some(), case["ok"] == true, "{case}");
    }
    for case in cases("chainIds") {
        let id = case["value"].as_u64().unwrap();
        let provider = OnChain {
            chain_id: json!(format!("0x{id:x}")),
            methods: Default::default(),
        };
        refused(specifier::check_chain(&provider, id).await, &case);
    }
    let data =
        |case: &Json| hex(case["data"].as_str().unwrap().strip_prefix("0x").unwrap()).unwrap();
    for case in cases("workerResolvers") {
        match decode_string_array(&data(&case)) {
            Ok(resolvers) => assert_eq!(json!(resolvers), case["resolvers"], "{case}"),
            Err(error) => assert_eq!(error.code().as_str(), case["code"], "{case}"),
        }
    }
    for case in cases("workerHash") {
        match decode_bytes32(&data(&case)) {
            Ok(hash) => assert_eq!(format!("0x{}", to_hex(&hash)), case["hash"], "{case}"),
            Err(error) => assert_eq!(error.code().as_str(), case["code"], "{case}"),
        }
    }
}
