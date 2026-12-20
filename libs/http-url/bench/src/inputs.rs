use crate::libraries::{Case, Op};

const WHATWG_PREFIX: &str = "wpt-";

const ALCHEMY: &str = "https://eth-mainnet.g.alchemy.com/v2/kq3Zx8VtY2bN7mRw4LcP9sFdHj6GaE1u";

const RPC_DOMAINS: &[&str] = &[
    ALCHEMY,
    "https://rpc.example.org:8545/",
    "https://mainnet.infura.io/v3/9aa3d95b3bc440fa88ea12eaa4456161",
    "https://ethereum-sepolia-rpc.publicnode.com",
    "http://localhost:8545",
    "https://arb1.arbitrum.io/rpc",
];

const RPC_ADDRESSES: &[&str] = &[
    "http://127.0.0.1:8545",
    "http://10.0.0.12:8545/",
    "http://[::1]:8545/",
    "https://[2001:db8::8a2e:370:7334]/rpc",
    "http://[fe80::1]:8546/ws",
];

const RPC_QUERIES: &[&str] = &[
    "https://rpc.example.org/v1?apikey=c0ffee1234&network=mainnet",
    "https://api.example.com/rpc?chain=1#section",
    "https://rpc.ankr.com/eth?x=1&y=two&z=3",
    "https://gateway.example.net/v1/rpc?token=abc.def.ghi",
];

const RPC_ESCAPES: &[&str] = &[
    "https://rpc.example.org/a%20b/%7Euser/",
    "https://rpc.example.org/v2/key%2Fwith%2Fslashes?q=a%26b",
    "https://RPC.Example.ORG:443/./v1/../v2/%2e/key",
    "https://rpc.example.org/path with space/{id}?q=it's",
];

const REDIRECT_BASE: &str =
    "https://eth-mainnet.g.alchemy.com/v2/kq3Zx8VtY2bN7mRw4LcP9sFdHj6GaE1u?network=mainnet";

const REDIRECT_ABSOLUTE: &[&str] = &[
    "https://eth-mainnet-2.g.alchemy.com/v2/kq3Zx8VtY2bN7mRw4LcP9sFdHj6GaE1u",
    "http://rpc.example.org:8545/",
    "https://[2001:db8::1]/rpc",
];

const REDIRECT_PATH_ABSOLUTE: &[&str] = &[
    "/v3/kq3Zx8VtY2bN7mRw4LcP9sFdHj6GaE1u",
    "/v2/key?retry=1",
    "/rpc#x",
];

const REDIRECT_RELATIVE: &[&str] = &["key2", "../v3/key", "./next?page=2", "?page=2"];

const REDIRECT_SCHEME_RELATIVE: &[&str] = &[
    "//cdn.example.com/v2/key",
    "//rpc.example.org:8545/",
    "//10.0.0.1/rpc",
];

fn owned(inputs: &[&str]) -> Vec<String> {
    inputs.iter().map(|&input| input.to_owned()).collect()
}

fn corpus() -> Vec<String> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../fuzz/corpus/parse");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .expect("the parse corpus")
        .map(|entry| entry.expect("a corpus entry").path())
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with(WHATWG_PREFIX))
        })
        .collect();
    paths.sort();
    paths
        .iter()
        .map(|path| {
            let data = std::fs::read(path).expect("a corpus file");
            String::from_utf8_lossy(&data).into_owned()
        })
        .collect()
}

fn accepted_by_both(inputs: &[String]) -> Vec<String> {
    inputs
        .iter()
        .filter(|input| http_url::Url::parse(input).is_ok() && url::Url::parse(input).is_ok())
        .cloned()
        .collect()
}

fn case(name: &'static str, op: Op, inputs: Vec<String>) -> Case {
    Case { name, op, inputs }
}

pub(crate) fn cases() -> Vec<Case> {
    let endpoints: Vec<String> = [RPC_DOMAINS, RPC_ADDRESSES, RPC_QUERIES, RPC_ESCAPES]
        .concat()
        .iter()
        .map(|&input| input.to_owned())
        .collect();
    let whatwg = corpus();
    let whatwg_http = accepted_by_both(&whatwg);
    vec![
        case("parse rpc-domain", Op::Parse, owned(RPC_DOMAINS)),
        case("parse rpc-ip", Op::Parse, owned(RPC_ADDRESSES)),
        case("parse rpc-query", Op::Parse, owned(RPC_QUERIES)),
        case("parse rpc-escapes", Op::Parse, owned(RPC_ESCAPES)),
        case("parse whatwg-all", Op::Parse, whatwg),
        case("parse whatwg-http", Op::Parse, whatwg_http),
        case(
            "join absolute",
            Op::Join(REDIRECT_BASE),
            owned(REDIRECT_ABSOLUTE),
        ),
        case(
            "join path-absolute",
            Op::Join(REDIRECT_BASE),
            owned(REDIRECT_PATH_ABSOLUTE),
        ),
        case(
            "join relative",
            Op::Join(REDIRECT_BASE),
            owned(REDIRECT_RELATIVE),
        ),
        case(
            "join scheme-relative",
            Op::Join(REDIRECT_BASE),
            owned(REDIRECT_SCHEME_RELATIVE),
        ),
        case("authority", Op::Authority, endpoints.clone()),
        case("path_and_query", Op::PathAndQuery, endpoints.clone()),
        case("same_origin", Op::SameOrigin, endpoints.clone()),
        case("without_fragment", Op::WithoutFragment, endpoints),
    ]
}
