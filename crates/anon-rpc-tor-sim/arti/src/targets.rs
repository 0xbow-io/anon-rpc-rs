use std::fmt::Write as _;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::path::PathBuf;

use anon_rpc_tor::rng::Drbg;
use anon_rpc_tor_sim::Draw as _;
use anon_rpc_tor_sim::world::seeded;
use arti_client::config::TorClientConfigBuilder;
use arti_client::{BootstrapBehavior, ErrorKind as EK, HasKind as _, TorClient};
use tor_cell::relaycell::msg::{Begin, BeginAddr, BeginHostname, Body as _};
use tor_rtcompat::ToplevelBlockOn as _;
use tor_rtmock::MockRuntime;

pub const VECTORS: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../anon-rpc-tor/tests/vectors/targets.txt"
);

pub const ALLOWED: &str = "allowed";
pub const PORT: u16 = 443;
const DRAWN_V4: u64 = 768;
const DRAWN_V6: u64 = 384;
const DRAWN_NEAR: u64 = 512;

const HEADER: &str = "\
# The stream targets Arti 0.49 refuses before it opens a stream, written by
# `cargo run --bin target-vectors` in crates/anon-rpc-tor-sim/arti.
# `target <kind> <port> <host>`: what `TorClient::connect((host, port))` gives on
# an unbootstrapped client. `allowed` stands for Arti's `BootstrapRequired`: the
# target passed its address checks. The host is the rest of the line.
# `begin <addrport> <host>`, for each allowed target: the ADDRPORT that Arti's
# `ClientTunnel::begin_stream` writes in its BEGIN for that host.
";

const NAMED: &[&str] = &[
    "",
    "localhost",
    "LOCALHOST",
    "LocalHost",
    "localhost.",
    "localhost.localdomain",
    "foo.localhost",
    "localhost-1",
    "127.0.0.1",
    "127.0.0.1.",
    "127.1",
    "0x7f.0.0.1",
    "2130706433",
    "010.0.0.1",
    "127.255.255.255",
    "10.0.0.1",
    "10.255.255.1",
    "172.16.0.1",
    "172.31.255.255",
    "172.32.0.1",
    "172.15.255.255",
    "192.168.0.1",
    "192.169.0.1",
    "169.254.0.1",
    "169.255.0.1",
    "100.64.0.1",
    "100.127.255.255",
    "100.128.0.1",
    "100.63.255.255",
    "0.0.0.0",
    "0.0.0.1",
    "255.255.255.255",
    "255.255.255.254",
    "224.0.0.1",
    "239.255.255.255",
    "240.0.0.1",
    "8.8.8.8",
    "192.0.2.1",
    "198.18.0.1",
    "::1",
    "[::1]",
    "::",
    "[::]",
    "::ffff:127.0.0.1",
    "::ffff:7f00:1",
    "[::ffff:7f00:1]",
    "::ffff:a00:1",
    "::ffff:8.8.8.8",
    "::127.0.0.1",
    "fc00::1",
    "fd12:3456::1",
    "fe80::1",
    "fe80::1%en0",
    "febf::1",
    "fec0::1",
    "ff02::1",
    "ff00::",
    "2001:db8::1",
    "[2001:db8::1]",
    "2606:4700::1111",
    "2001:DB8:0:0::1",
    "2001:0db8:0000:0000:0000:0000:0000:0001",
    "2606:4700:0:0:0:0:0:1111",
    "2A00:1450:4001:82B::200E",
    "::FFFF:8.8.8.8",
    "::ffff:808:808",
    "64:FF9B::808:808",
    "64:ff9b::7f00:1",
    "example.com",
    "Example.COM",
    "example.com.",
    "rpc_node.example.com",
    "-bad.example.com",
    "bad-.example.com",
    "a..b",
    ".example.com",
    "bücher.de",
    "xn--bcher-kva.de",
    "localhost:80",
    " localhost",
    "eth.llamarpc.com",
    "ETH.LlamaRPC.com",
    "Rpc-Node.Example.ORG",
    "MAINNET.infura.IO",
    "ethereum-rpc.publicnode.com",
    "a_b.onion",
];

fn drawn_v4(rng: &mut Drbg) -> Ipv4Addr {
    Ipv4Addr::from(u32::try_from(rng.draw(1 << 32)).expect("32 bits"))
}

fn drawn_v6(rng: &mut Drbg) -> Ipv6Addr {
    let high = u128::from(rng.draw(u64::MAX));
    let low = u128::from(rng.draw(u64::MAX));
    Ipv6Addr::from((high << 64) | low)
}

fn near(rng: &mut Drbg) -> IpAddr {
    const V4_PREFIXES: &[[u8; 2]] = &[
        [100, 63],
        [100, 64],
        [100, 127],
        [100, 128],
        [172, 15],
        [172, 16],
        [172, 31],
        [172, 32],
        [169, 254],
        [192, 168],
        [127, 0],
        [0, 0],
        [224, 0],
        [239, 255],
        [240, 0],
        [255, 255],
    ];
    const V6_PREFIXES: &[u16] = &[
        0xfbff, 0xfc00, 0xfdff, 0xfe00, 0xfe7f, 0xfe80, 0xfebf, 0xfec0, 0xfeff, 0xff00, 0x0000,
    ];
    let pick = |rng: &mut Drbg, len: usize| usize::try_from(rng.draw(len as u64)).expect("small");
    if rng.draw(2) == 0 {
        let [first, second] = V4_PREFIXES[pick(rng, V4_PREFIXES.len())];
        let [.., third, fourth] = drawn_v4(rng).octets();
        return IpAddr::V4(Ipv4Addr::new(first, second, third, fourth));
    }
    let mut segments = drawn_v6(rng).segments();
    segments[0] = V6_PREFIXES[pick(rng, V6_PREFIXES.len())];
    if segments[0] == 0 {
        segments[1..5].fill(0);
        segments[5] = [0, 0xffff][pick(rng, 2)];
    }
    IpAddr::V6(Ipv6Addr::from(segments))
}

pub fn hosts() -> Vec<(String, u16)> {
    let mut hosts: Vec<(String, u16)> = NAMED
        .iter()
        .map(|host| ((*host).to_owned(), PORT))
        .collect();
    hosts.push(("example.com".to_owned(), 0));
    hosts.push(("127.0.0.1".to_owned(), 0));
    hosts.push(("a".repeat(63) + ".com", PORT));
    hosts.push(("a".repeat(64) + ".com", PORT));
    let labels = vec!["a".repeat(63); 4].join(".");
    hosts.push((labels[..253].to_owned(), PORT));
    hosts.push((labels[..254].to_owned(), PORT));
    let mut rng = seeded(0, b"targets");
    for _ in 0..DRAWN_V4 {
        hosts.push((drawn_v4(&mut rng).to_string(), PORT));
    }
    for _ in 0..DRAWN_V6 {
        hosts.push((drawn_v6(&mut rng).to_string(), PORT));
    }
    for _ in 0..DRAWN_NEAR {
        let address = near(&mut rng);
        let host = match address {
            IpAddr::V6(v6) if rng.draw(4) == 0 => format!("[{v6}]"),
            IpAddr::V4(v4) if rng.draw(4) == 0 => v4.to_ipv6_mapped().to_string(),
            other => other.to_string(),
        };
        hosts.push((host, PORT));
    }
    hosts
}

fn arti_kind(client: &TorClient<MockRuntime>, host: &str, port: u16) -> EK {
    match client
        .runtime()
        .clone()
        .block_on(client.connect((host, port)))
    {
        Ok(_) => panic!("an unbootstrapped client opened {host}:{port}"),
        Err(error) => error.kind(),
    }
}

pub fn arti_addrport(host: &str, port: u16) -> String {
    let addr = match host.parse() {
        Ok(ip) => BeginAddr::Ip(ip),
        Err(_) => BeginAddr::Hostname(BeginHostname::new(host).expect("a BEGIN hostname")),
    };
    let port = std::num::NonZero::new(port).expect("a nonzero port");
    let mut body = Vec::new();
    Begin::new(addr.encode(), port, 0)
        .encode_onto(&mut body)
        .expect("a BEGIN body encodes");
    let end = body.iter().position(|&byte| byte == 0).expect("a NUL");
    String::from_utf8(body[..end].to_vec()).expect("an ASCII ADDRPORT")
}

fn state_dirs() -> (PathBuf, PathBuf) {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/target-vectors");
    (root.join("state"), root.join("cache"))
}

pub fn render() -> String {
    let (state, cache) = state_dirs();
    let mut builder = TorClientConfigBuilder::from_directories(state, cache);
    builder.storage().permissions().dangerously_trust_everyone();
    let config = builder.build().expect("an Arti config");
    let runtime = MockRuntime::new();
    let client = TorClient::with_runtime(runtime)
        .config(config)
        .bootstrap_behavior(BootstrapBehavior::Manual)
        .create_unbootstrapped()
        .expect("an unbootstrapped Arti client");
    let mut out = String::from(HEADER);
    let mut allowed = Vec::new();
    for (host, port) in hosts() {
        let name = match arti_kind(&client, &host, port) {
            EK::BootstrapRequired => {
                allowed.push((host.clone(), port));
                ALLOWED.to_owned()
            }
            kind => format!("{kind:?}"),
        };
        let _ = writeln!(out, "target {name} {port} {host}");
    }
    for (host, port) in allowed {
        let _ = writeln!(out, "begin {} {host}", arti_addrport(&host, port));
    }
    out
}
