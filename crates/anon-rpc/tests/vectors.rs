use std::path::Path;

use anon_rpc::{
    ErrorCode,
    vectors::{Outcome, RouteHealth, TOR_EXIT_FAILURE_KINDS, host_of, is_global},
};
use serde_json::Value;

const ROUTE_HEALTH: &str = include_str!("../src/tests/fixtures/route-health.json");

#[test]
fn route_health_matches_the_shared_cases() {
    let fixture: Value = serde_json::from_str(ROUTE_HEALTH).unwrap();
    let cases = fixture["cases"].as_array().unwrap();
    assert_ne!(cases.len(), 0);
    println!("route-health.json: {} cases", cases.len());
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let mut health = RouteHealth::default();
        let mut sent = Vec::new();
        for step in case["steps"].as_array().unwrap() {
            if let Some(host) = step["send"].as_str() {
                sent.push((host, health.sent(host)));
                continue;
            }
            let at = usize::try_from(step["settle"].as_u64().unwrap()).unwrap();
            let (host, answers) = sent[at];
            let outcome = match step["outcome"].as_str().unwrap() {
                "answered" => Outcome::Answered,
                "failed" => Outcome::Failed,
                "timeout" => Outcome::Timeout,
                "abandoned" => Outcome::Abandoned,
                other => panic!("{name}: unknown outcome {other}"),
            };
            assert_eq!(
                health.settled(host, outcome, answers),
                step["replace"].as_bool().unwrap(),
                "{name}: {step}"
            );
        }
    }
}

#[test]
fn a_calls_host_is_its_authority_without_userinfo_in_lowercase() {
    assert_eq!(
        host_of("https://User:pw@RPC.Example:8545/x?y"),
        "rpc.example:8545"
    );
    assert_eq!(host_of("http://localhost:3000/"), "localhost:3000");
    assert_eq!(host_of("/relative"), "/relative");
}

#[test]
fn codes_match_the_specification() {
    let spec = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../SPEC.md"))
        .expect("read SPEC.md");
    let union = spec
        .split_once("export type KpsErrorCode =")
        .and_then(|(_, rest)| rest.split_once(';'))
        .expect("SPEC.md defines KpsErrorCode")
        .0;
    let expected: Vec<&str> = union.split('"').skip(1).step_by(2).collect();

    let codes = [
        ErrorCode::Cancelled,
        ErrorCode::Closed,
        ErrorCode::Reset,
        ErrorCode::Timeout,
        ErrorCode::NetworkError,
        ErrorCode::ProtocolError,
        ErrorCode::Unsupported,
        ErrorCode::TooLarge,
        ErrorCode::QueueFull,
        ErrorCode::PermissionDenied,
        ErrorCode::InternalError,
    ];
    let actual: Vec<&str> = codes.iter().map(|code| code.as_str()).collect();
    assert_eq!(actual, expected);
}

#[test]
fn tor_exit_failure_kinds_are_the_catalogs() {
    assert_eq!(
        TOR_EXIT_FAILURE_KINDS,
        anon_rpc_catalog::TOR_EXIT_FAILURE_KINDS
    );
}

#[cfg(feature = "tor")]
#[test]
fn tor_exit_failure_kinds_are_artis() {
    use anon_rpc::vectors::arti_client::ErrorKind as K;
    let kinds = [
        K::RemoteNetworkTimeout,
        K::RemoteNetworkFailed,
        K::RemoteStreamError,
        K::RemoteStreamClosed,
        K::RemoteStreamReset,
        K::ExitTimeout,
        K::ExitPolicyRejected,
        K::RemoteHostNotFound,
        K::RemoteHostResolutionFailed,
        K::CircuitCollapse,
        K::CircuitRefused,
        K::TorNetworkTimeout,
        K::RelayTooBusy,
    ];
    assert_eq!(
        kinds.map(|kind| format!("{kind:?}")),
        TOR_EXIT_FAILURE_KINDS
    );
}

#[test]
fn refuses_the_hosts_own_networks() {
    for ip in [
        "127.0.0.1",
        "10.1.2.3",
        "172.31.0.1",
        "192.168.1.1",
        "169.254.169.254",
        "100.64.0.1",
        "0.0.0.0",
        "::1",
        "::",
        "fd00::1",
        "fe80::1",
        "::ffff:127.0.0.1",
        "::ffff:8.8.8.8",
    ] {
        assert!(!is_global(ip.parse().unwrap()), "{ip}");
    }
    for ip in ["8.8.8.8", "172.32.0.1", "2001:4860:4860::8888"] {
        assert!(is_global(ip.parse().unwrap()), "{ip}");
    }
}

#[test]
fn the_default_directories_sit_under_the_given_roots() {
    assert_eq!(
        anon_rpc::paths::tor_state_dir(Some(Path::new("root"))),
        Path::new("root/anon-rpc/tor-state")
    );
    assert_eq!(
        anon_rpc::paths::tor_cache_dir(Some(Path::new("root"))),
        Path::new("root/anon-rpc/tor-cache")
    );
}
