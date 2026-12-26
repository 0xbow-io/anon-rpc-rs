mod heap;
#[path = "../../fuzz/src/oracle/mod.rs"]
#[expect(
    dead_code,
    unused_imports,
    reason = "the oracle holds every wire type, and the bench runs a few"
)]
mod oracle;

use std::{hint::black_box, time::Instant};

use anon_rpc::{Body, LogArg, LogLevel, Method, Request, RequestFields};
use anon_rpc_wire::{
    BufferedRequest, BufferedResponse, LogEntry, RequestHead, ResponseHead, Value,
};
use ct_base64::Alphabet;

const USAGE: &str = "usage: codecs [<workload> <ours|theirs> <count>]";
const WORKLOADS: [&str; 7] = [
    "head",
    "head-fields",
    "response",
    "buffered-in",
    "buffered-out",
    "log",
    "value",
];
const TIMED_RUNS: u32 = 2_000;
const TIMED_REPEATS: usize = 9;
const REQUEST_BODY: usize = 1_024;
const RESPONSE_BODY: usize = 4_096;

struct Fixture {
    plain: Vec<u8>,
    head: Vec<u8>,
    headers: Vec<(String, String)>,
    buffered: Vec<u8>,
    body: Vec<u8>,
    entry: anon_rpc::LogEntry,
    value: Vec<u8>,
}

fn headers() -> Vec<(String, String)> {
    [
        ("content-type", "application/json; charset=utf-8"),
        ("content-length", "4096"),
        ("cache-control", "no-store"),
        ("date", "Sun, 20 Dec 2026 06:00:00 GMT"),
        ("server", "nginx"),
        ("vary", "Accept-Encoding"),
        ("x-request-id", "3c5f0e8a-1b2c-3d4e-5f60-718293a4b5c6"),
        (
            "strict-transport-security",
            "max-age=63072000; includeSubDomains",
        ),
    ]
    .into_iter()
    .map(|(name, value)| (name.to_owned(), value.to_owned()))
    .collect()
}

const PLAIN: &str = concat!(
    r#"{"method":"post","url":"https://eth.example.org/v1/mainnet","#,
    r#""headers":[["content-type","application/json"],["accept","application/json"],"#,
    r#"["authorization","Bearer 3c5f0e8a1b2c3d4e5f60718293a4b5c6"],["x-client","anon-rpc/0.1"]]}"#
);

fn fixture() -> Fixture {
    let head = concat!(
        r#"{"method":"post","url":"https://eth.example.org/v1/mainnet","#,
        r#""headers":[["content-type","application/json"],["accept","application/json"],"#,
        r#"["authorization","Bearer 3c5f0e8a1b2c3d4e5f60718293a4b5c6"],["x-client","anon-rpc/0.1"]],"#,
        r#""redirect":"manual","fields":{"map":[["chain",1],["label","mainnet"],"#,
        r#"["retry",{"undefined":true}]]}}"#
    );
    let request_body: Vec<u8> = (0..REQUEST_BODY)
        .map(|i| (i * 31 % 251).to_le_bytes()[0])
        .collect();
    let buffered = format!(
        r#"{{"head":{PLAIN},"body":"{}"}}"#,
        ct_base64::encode(&request_body, Alphabet::Standard)
    );
    let entry = anon_rpc::LogEntry {
        level: LogLevel::Info,
        args: vec![
            LogArg::String("fetched".to_owned()),
            LogArg::Number(200.0),
            LogArg::Object(vec![
                (
                    "url".to_owned(),
                    LogArg::String("https://eth.example.org/v1".to_owned()),
                ),
                ("ms".to_owned(), LogArg::Number(41.5)),
            ]),
            LogArg::Bytes(request_body[..64].to_vec()),
        ],
    };
    let value = concat!(
        r#"{"map":[["id",7],["method","eth_call"],["params",[{"map":[["to","0x5f5f5f5f5f5f5f5f5f5f"],"#,
        r#"["data","0x8da5cb5b"]]},"pending"]],["nan",{"number":"NaN"}],"#,
        r#"["raw",{"bytes":"AAECAwQFBgcICQoLDA0ODw=="}]]}"#
    );
    Fixture {
        plain: PLAIN.as_bytes().to_vec(),
        head: head.as_bytes().to_vec(),
        headers: headers(),
        buffered: buffered.into_bytes(),
        body: (0..RESPONSE_BODY)
            .map(|i| (i * 17 % 253).to_le_bytes()[0])
            .collect(),
        entry,
        value: value.as_bytes().to_vec(),
    }
}

fn normalize_method(method: &str) -> Method {
    let upper = method.to_ascii_uppercase();
    let method = match upper.as_str() {
        "CONNECT" | "TRACE" | "TRACK" => panic!("a forbidden method"),
        "DELETE" | "GET" | "HEAD" | "OPTIONS" | "POST" | "PUT" => &upper,
        _ => method,
    };
    Method::new(method).expect("a method")
}

fn theirs_request(head: oracle::RequestHead, body: Body) -> Request {
    let method = head.method.as_deref().map_or(Method::GET, normalize_method);
    let fields = match head
        .fields
        .as_ref()
        .map(oracle::value)
        .transpose()
        .expect("fields")
    {
        None => None,
        Some(anon_rpc::Value::Map(entries)) => Some(RequestFields(entries)),
        Some(_) => panic!("request fields are a map"),
    };
    let redirect = match head.redirect.unwrap_or_default() {
        oracle::Redirect::Follow => anon_rpc::Redirect::Follow,
        oracle::Redirect::Manual => anon_rpc::Redirect::Manual,
        oracle::Redirect::Error => anon_rpc::Redirect::Error,
    };
    let mut request = Request::new(method, head.url)
        .with_body(body)
        .with_redirect(redirect);
    for (name, value) in head.headers.unwrap_or_default() {
        request.headers.append(&name, value).expect("a header");
    }
    request.fields = fields;
    request
}

fn reached(request: &Request) -> usize {
    request.url.len() + request.headers.iter().count() + usize::from(request.fields.is_some())
}

fn ours_head_of(text: &[u8]) -> usize {
    let head: RequestHead = anon_rpc_wire::parse(text, "request head").expect("a head");
    reached(&head.request(Body::empty()).expect("a request"))
}

fn theirs_head_of(text: &[u8]) -> usize {
    let head: oracle::RequestHead = oracle::parse(text, "request head").expect("a head");
    reached(&theirs_request(head, Body::empty()))
}

fn ours_head(f: &Fixture) -> usize {
    ours_head_of(&f.plain)
}

fn theirs_head(f: &Fixture) -> usize {
    theirs_head_of(&f.plain)
}

fn ours_head_fields(f: &Fixture) -> usize {
    ours_head_of(&f.head)
}

fn theirs_head_fields(f: &Fixture) -> usize {
    theirs_head_of(&f.head)
}

fn ours_response(f: &Fixture) -> usize {
    let head = ResponseHead {
        status: 200,
        headers: f.headers.clone(),
        url: "https://eth.example.org/v1/mainnet".to_owned(),
        body: 7,
    };
    anon_rpc_wire::render(&head).len()
}

fn theirs_response(f: &Fixture) -> usize {
    let head = oracle::ResponseHead {
        status: 200,
        headers: f.headers.clone(),
        url: "https://eth.example.org/v1/mainnet".to_owned(),
        body: 7,
    };
    oracle::render(&head).len()
}

fn ours_buffered_in(f: &Fixture) -> usize {
    let request: BufferedRequest = anon_rpc_wire::parse(&f.buffered, "request").expect("a request");
    reached(&request.request().expect("a request"))
}

fn theirs_buffered_in(f: &Fixture) -> usize {
    let request: oracle::BufferedRequest =
        oracle::parse(&f.buffered, "request").expect("a request");
    let body = match request.body {
        None => Body::empty(),
        Some(encoded) => Body::from(oracle::decode_body(&encoded).expect("base64")),
    };
    reached(&theirs_request(request.head, body))
}

fn ours_buffered_out(f: &Fixture) -> usize {
    let response = BufferedResponse {
        status: 200,
        headers: f.headers.clone(),
        url: "https://eth.example.org/v1/mainnet".to_owned(),
        body: ct_base64::encode(&f.body, Alphabet::Standard),
        text: None,
    };
    anon_rpc_wire::render(&response).len()
}

fn theirs_buffered_out(f: &Fixture) -> usize {
    let response = oracle::BufferedResponse {
        status: 200,
        headers: f.headers.clone(),
        url: "https://eth.example.org/v1/mainnet".to_owned(),
        body: oracle::encode_body(&f.body),
        text: None,
    };
    oracle::render(&response).len()
}

fn ours_log(f: &Fixture) -> usize {
    anon_rpc_wire::render(&LogEntry::new(&f.entry)).len()
}

fn theirs_log(f: &Fixture) -> usize {
    let entry = oracle::LogEntry {
        level: oracle::LogLevel::Info,
        args: f.entry.args.iter().map(oracle::log_arg_json).collect(),
    };
    oracle::render(&entry).len()
}

fn ours_value(f: &Fixture) -> usize {
    let document: Value = anon_rpc_wire::parse(&f.value, "value").expect("a value");
    let value = anon_rpc_wire::value(&document).expect("a plain value");
    anon_rpc_wire::render(&anon_rpc_wire::value_json(&value)).len()
}

fn theirs_value(f: &Fixture) -> usize {
    let document: serde_json::Value = oracle::parse(&f.value, "value").expect("a value");
    let value = oracle::value(&document).expect("a plain value");
    oracle::render(&oracle::value_json(&value)).len()
}

type Run = fn(&Fixture) -> usize;

fn run_of(workload: &str, side: &str) -> Run {
    match (workload, side) {
        ("head", "ours") => ours_head,
        ("head", "theirs") => theirs_head,
        ("head-fields", "ours") => ours_head_fields,
        ("head-fields", "theirs") => theirs_head_fields,
        ("response", "ours") => ours_response,
        ("response", "theirs") => theirs_response,
        ("buffered-in", "ours") => ours_buffered_in,
        ("buffered-in", "theirs") => theirs_buffered_in,
        ("buffered-out", "ours") => ours_buffered_out,
        ("buffered-out", "theirs") => theirs_buffered_out,
        ("log", "ours") => ours_log,
        ("log", "theirs") => theirs_log,
        ("value", "ours") => ours_value,
        ("value", "theirs") => theirs_value,
        _ => panic!("{USAGE}"),
    }
}

fn nanos_per_run(run: Run, f: &Fixture) -> (f64, f64, f64) {
    let mut samples: Vec<f64> = (0..TIMED_REPEATS)
        .map(|_| {
            let start = Instant::now();
            for _ in 0..TIMED_RUNS {
                black_box(run(black_box(f)));
            }
            start.elapsed().as_secs_f64() * 1e9 / f64::from(TIMED_RUNS)
        })
        .collect();
    samples.sort_by(f64::total_cmp);
    (
        samples[TIMED_REPEATS / 2],
        samples[0],
        samples[TIMED_REPEATS - 1],
    )
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let f = fixture();
    for workload in WORKLOADS {
        let (ours, theirs) = (run_of(workload, "ours"), run_of(workload, "theirs"));
        assert_eq!(ours(&f), theirs(&f), "the {workload} workloads agree");
    }
    if let [workload, side, count] = args.as_slice() {
        let run = run_of(workload, side);
        let count: u64 = count.parse().expect(USAGE);
        for _ in 0..count {
            black_box(run(black_box(&f)));
        }
        return;
    }
    assert!(args.is_empty(), "{USAGE}");
    println!("| Workload | Side | Allocations | Peak heap bytes | ns per run (min to max) |");
    println!("| --- | --- | --- | --- | --- |");
    for workload in WORKLOADS {
        for side in ["ours", "theirs"] {
            let run = run_of(workload, side);
            let (_, usage) = heap::usage_of(|| black_box(run(&f)));
            let (median, low, high) = nanos_per_run(run, &f);
            println!(
                "| {workload} | {side} | {} | {} | {median:.0} ({low:.0} to {high:.0}) |",
                usage.allocations, usage.peak_bytes
            );
        }
    }
}
