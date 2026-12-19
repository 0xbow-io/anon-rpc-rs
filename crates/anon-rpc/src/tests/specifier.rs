//! Worker identity (§4 to §4.1) through a local provider.

use std::sync::Arc;

use futures_util::future::BoxFuture;
use serde_json::{Value as Json, json};

use crate::{
    Address, Error, ErrorCode, RpcProvider,
    specifier::{self, Specifier, decode_bytes32, decode_string_array, hex, keccak256, to_hex},
};

const ADDRESS: &str = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";

/// A chain whose specifier pins `hash` and lists `resolvers`.
struct Chain {
    hash: [u8; 32],
    resolvers: Vec<String>,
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
fn encode_strings(strings: &[String]) -> Vec<u8> {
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
async fn reads_what_a_specifier_pins_through_its_provider() {
    let pinned = Specifier {
        hash: [0xab; 32],
        resolvers: vec!["https://a.example/w.js".to_owned(), "kps:x/y".to_owned()],
    };
    let chain = Chain {
        hash: pinned.hash,
        resolvers: pinned.resolvers.clone(),
    };
    let read = specifier::read(&chain, &ADDRESS.parse().unwrap())
        .await
        .unwrap();
    assert_eq!(read, pinned);
}

#[test]
fn refuses_a_specifier_that_pins_another_hash() {
    let pinned = Specifier {
        hash: keccak256(b"bundle"),
        resolvers: Vec::new(),
    };
    specifier::check_hash(&pinned, &keccak256(b"bundle")).unwrap();
    let error = specifier::check_hash(&pinned, &[0xab; 32]).unwrap_err();
    assert_eq!(error.code(), ErrorCode::ProtocolError);
    assert_eq!(
        error.to_string(),
        format!(
            "the specifier pins bundle 0x{}, but this host expects 0x{}",
            to_hex(&keccak256(b"bundle")),
            "ab".repeat(32)
        )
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

/// The shared cases of §4 checks and reads, which harness-core runs too.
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
