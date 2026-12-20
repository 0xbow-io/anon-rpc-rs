#[path = "support/run.rs"]
mod run;

use std::{fmt::Write as _, future::Future, time::Duration};

use anon_rpc::{
    Address, BoxFuture, Error, ErrorCode, RpcProvider,
    specifier::{self, Specifier, keccak256},
};
use json::{Value as Json, json};

const TEST_LIMIT: Duration = Duration::from_secs(60);
const ADDRESS: &str = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";
const SPECIFIER_CHECKS: &str = include_str!("../src/tests/fixtures/specifier-checks.json");

fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut out, b| {
        write!(out, "{b:02x}").unwrap();
        out
    })
}

fn from_hex(text: &str) -> Vec<u8> {
    let digits = text.strip_prefix("0x").unwrap();
    (0..digits.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&digits[at..at + 2], 16).unwrap())
        .collect()
}

struct Chain {
    hash: Vec<u8>,
    resolvers: Vec<u8>,
}

impl RpcProvider for Chain {
    fn request<'a>(&'a self, method: &'a str, params: Json) -> BoxFuture<'a, Result<Json, Error>> {
        Box::pin(async move {
            assert_eq!(method, "eth_call");
            assert_eq!(params[0]["to"], ADDRESS);
            assert_eq!(params[1], "latest");
            let data = match params[0]["data"].as_str().unwrap() {
                "0x3898587d" => &self.hash,
                "0x1c67ff29" => &self.resolvers,
                other => panic!("unexpected selector {other}"),
            };
            Ok(json!(format!("0x{}", to_hex(data))))
        })
    }
}

async fn read(hash: Vec<u8>, resolvers: Vec<u8>) -> Result<Specifier, Error> {
    let chain = Chain { hash, resolvers };
    specifier::read(&chain, &ADDRESS.parse().unwrap()).await
}

fn word(n: usize) -> [u8; 32] {
    let mut word = [0; 32];
    word[24..].copy_from_slice(&u64::try_from(n).unwrap().to_be_bytes());
    word
}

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

fn block_on<F: Future>(future: F) -> F::Output {
    run::run(TEST_LIMIT, future).expect("the future finishes within TEST_LIMIT")
}

#[test]
fn decodes_a_specifier_and_refuses_malformed_returns() {
    let strings = vec!["https://a.example/w.js".to_owned(), "kps:x/y".to_owned()];
    let encoded = encode_strings(&strings);
    let resolvers = |data: &[u8]| block_on(read(vec![7; 32], data.to_vec()));
    let read_resolvers = resolvers(&encoded).unwrap();
    assert_eq!(read_resolvers.resolvers, strings);
    assert_eq!(read_resolvers.hash, [7; 32]);

    let truncated = &encoded[..encoded.len() - 40];
    assert_eq!(
        resolvers(truncated).unwrap_err().code(),
        ErrorCode::ProtocolError
    );
    let short_hash = block_on(read(vec![7; 31], encoded.clone()));
    assert_eq!(short_hash.unwrap_err().code(), ErrorCode::ProtocolError);

    let mut offset = encoded.clone();
    offset[..32].copy_from_slice(&word(encoded.len()));
    assert!(resolvers(&offset).is_err());

    let mut length = encoded.clone();
    length[32..64].copy_from_slice(&word(1 << 40));
    assert!(resolvers(&length).is_err());
    let mut huge = encoded;
    huge[32..64].copy_from_slice(&[0xff; 32]);
    assert!(resolvers(&huge).is_err());
}

#[test]
fn reads_what_a_specifier_pins_through_its_provider() {
    block_on(async {
        let pinned = Specifier {
            hash: [0xab; 32],
            resolvers: vec!["https://a.example/w.js".to_owned(), "kps:x/y".to_owned()],
        };
        let read = read(pinned.hash.to_vec(), encode_strings(&pinned.resolvers))
            .await
            .unwrap();
        assert_eq!(read, pinned);
    });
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

struct OnChain {
    chain_id: Json,
}

impl RpcProvider for OnChain {
    fn request<'a>(&'a self, method: &'a str, params: Json) -> BoxFuture<'a, Result<Json, Error>> {
        Box::pin(async move {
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

#[test]
fn refuses_a_chain_id_that_is_not_a_quantity() {
    block_on(async {
        let on_chain = |chain_id: Json| OnChain { chain_id };
        for answer in [
            json!("0x01"),
            json!("0x"),
            json!("1"),
            json!("0x+1"),
            json!("0xzz"),
            json!(1),
            json!(null),
        ] {
            let error = specifier::check_chain(&on_chain(answer.clone()), 1)
                .await
                .unwrap_err();
            assert_eq!(error.code(), ErrorCode::ProtocolError, "{answer}");
        }
        let zero = specifier::check_chain(&on_chain(json!("0x0")), 0)
            .await
            .unwrap_err();
        assert_eq!(zero.code(), ErrorCode::Unsupported);
        specifier::check_chain(&on_chain(json!("0x1")), 1)
            .await
            .unwrap();
        specifier::check_chain(&on_chain(json!("0xaa36a7")), 11_155_111)
            .await
            .unwrap();
    });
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

fn cases<'f>(fixture: &'f Json, name: &str) -> &'f Vec<Json> {
    let cases = fixture[name].as_array().unwrap();
    assert!(!cases.is_empty(), "{name}");
    println!("specifier-checks.json {name}: {} cases", cases.len());
    cases
}

fn refused(result: Result<(), Error>, case: &Json) {
    match result {
        Ok(()) => assert_eq!(case["ok"], true, "{case}"),
        Err(error) => {
            assert_eq!(case["ok"], false, "{case}");
            assert_eq!(error.code(), ErrorCode::Unsupported, "{case}");
        }
    }
}

#[test]
fn specifier_checks_match_the_shared_cases() {
    block_on(async {
        let fixture: Json = json::from_str(SPECIFIER_CHECKS).unwrap();
        for case in cases(&fixture, "addresses") {
            refused(
                case["value"].as_str().unwrap().parse::<Address>().map(drop),
                case,
            );
        }
        for case in cases(&fixture, "workerHashes") {
            let parsed = specifier::parse_hash(case["value"].as_str().unwrap());
            assert_eq!(parsed.is_some(), case["ok"] == true, "{case}");
        }
        for case in cases(&fixture, "chainIds") {
            let id = case["value"].as_u64().unwrap();
            let provider = OnChain {
                chain_id: json!(format!("0x{id:x}")),
            };
            refused(specifier::check_chain(&provider, id).await, case);
        }
        let data = |case: &Json| from_hex(case["data"].as_str().unwrap());
        for case in cases(&fixture, "workerResolvers") {
            match read(vec![0; 32], data(case)).await {
                Ok(read) => assert_eq!(json!(read.resolvers), case["resolvers"], "{case}"),
                Err(error) => assert_eq!(error.code().as_str(), case["code"], "{case}"),
            }
        }
        for case in cases(&fixture, "workerHash") {
            match read(data(case), encode_strings(&[])).await {
                Ok(read) => assert_eq!(format!("0x{}", to_hex(&read.hash)), case["hash"], "{case}"),
                Err(error) => assert_eq!(error.code().as_str(), case["code"], "{case}"),
            }
        }
    });
}

fn post_once(reply: &'static str) -> (String, std::thread::JoinHandle<String>) {
    use std::io::{BufRead as _, BufReader, Read as _, Write as _};
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}/", listener.local_addr().unwrap());
    let server = std::thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let mut reader = BufReader::new(stream);
        let mut length = 0;
        // Bound: a request head of at most 64 lines.
        for _ in 0..64 {
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            if let Some(value) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                length = value.trim().parse().unwrap();
            }
            if line == "\r\n" {
                break;
            }
        }
        let mut body = vec![0; length];
        reader.read_exact(&mut body).unwrap();
        let answer = format!(
            "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: {}\r\nconnection: close\r\n\r\n{reply}",
            reply.len()
        );
        reader.get_mut().write_all(answer.as_bytes()).unwrap();
        String::from_utf8(body).unwrap()
    });
    (url, server)
}

#[test]
fn the_http_provider_posts_the_json_rpc_body_serde_json_wrote() {
    block_on(async {
        let (url, server) = post_once(r#"{"jsonrpc":"2.0","id":1,"result":"0x01"}"#);
        let provider = anon_rpc::HttpRpcProvider::new(url);
        let params = json!([{"to": ADDRESS, "data": "0x3898587d"}, "latest"]);
        let result = provider.request("eth_call", params).await.unwrap();
        assert_eq!(result, json!("0x01"));
        assert_eq!(
            server.join().unwrap(),
            concat!(
                r#"{"id":1,"jsonrpc":"2.0","method":"eth_call","params":"#,
                r#"[{"data":"0x3898587d","to":"0x4fd77be300f31c5fe6ab266d35d27750a3478d27"},"latest"]}"#
            )
        );
    });
}
