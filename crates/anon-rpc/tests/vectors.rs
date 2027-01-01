use std::path::Path;

use anon_rpc::{
    ErrorCode,
    vectors::{Outcome, RouteHealth, TOR_EXIT_FAILURE_KINDS, host_of, is_global},
};
use json::Value;

const ROUTE_HEALTH: &str = include_str!("../src/tests/fixtures/route-health.json");

#[test]
fn route_health_matches_the_shared_cases() {
    let fixture: Value = json::from_str(ROUTE_HEALTH).unwrap();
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
fn tor_exit_failure_kinds_are_the_native_clients() {
    let names: Vec<&str> = anon_rpc_tor::kind::Kind::ALL
        .iter()
        .map(|kind| kind.name())
        .collect();
    for kind in TOR_EXIT_FAILURE_KINDS {
        assert!(
            names.contains(&kind),
            "{kind} is no kind of the native client"
        );
    }
}

#[cfg(feature = "tor")]
#[test]
fn every_native_failure_keeps_the_code_and_kind_the_bindings_exposed() {
    use anon_rpc::vectors::tor_error;
    use anon_rpc_tor::kind::Kind;
    use anon_rpc_tor_native::Failure;

    let storage = [
        Kind::FsPermissions,
        Kind::PersistentStateAccessFailed,
        Kind::PersistentStateCorrupted,
        Kind::CacheAccessFailed,
        Kind::CacheCorrupted,
    ];
    for &kind in Kind::ALL {
        let error = tor_error(&Failure::Tor {
            kind,
            detail: "detail".into(),
        });
        let code = if storage.contains(&kind) {
            ErrorCode::PermissionDenied
        } else {
            ErrorCode::NetworkError
        };
        assert_eq!(error.code, code, "{kind:?}");
        assert_eq!(error.kind.as_deref(), Some(kind.name()));
        assert_eq!(error.obsolete, kind == Kind::SoftwareDeprecated);
        assert!(error.message.contains("detail"));
    }
    for (failure, code) in [
        (Failure::Closed, ErrorCode::Closed),
        (Failure::Full("STREAMS_MAX"), ErrorCode::QueueFull),
        (Failure::NoDirectory, ErrorCode::PermissionDenied),
        (
            Failure::Net(poll_loop::NetError::Refused),
            ErrorCode::NetworkError,
        ),
    ] {
        let error = tor_error(&failure);
        assert_eq!(error.code, code, "{failure:?}");
        assert_eq!(error.kind, None);
        assert!(!error.obsolete);
    }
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

#[test]
fn headers_match_a_list_model_through_appends_inserts_and_removals() {
    const NAMES: [&str; 5] = ["Accept", "x-a", "X-B", "user-agent", "content-type"];
    const STEPS: u32 = 4000;
    let mut headers = anon_rpc::Headers::new();
    let mut model: Vec<(String, Vec<u8>)> = Vec::new();
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    for step in 0..STEPS {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let name = NAMES[usize::try_from(state % 5).unwrap()];
        let value = format!("v{step}").into_bytes();
        match (state >> 8) % 4 {
            0 | 1 => {
                headers.append(name, value.clone()).unwrap();
                let after = model
                    .iter()
                    .rposition(|(field, _)| field.eq_ignore_ascii_case(name))
                    .map_or(model.len(), |last| last + 1);
                model.insert(after, (name.to_ascii_lowercase(), value));
            }
            2 => {
                headers.insert(name, value.clone()).unwrap();
                model.retain(|(field, _)| !field.eq_ignore_ascii_case(name));
                model.push((name.to_ascii_lowercase(), value));
            }
            _ => {
                headers.remove(name);
                model.retain(|(field, _)| !field.eq_ignore_ascii_case(name));
            }
        }
        if model.len() > 64 {
            let oldest = model[0].0.clone();
            headers.remove(&oldest);
            model.retain(|(field, _)| *field != oldest);
        }
        let seen: Vec<(String, Vec<u8>)> = headers
            .iter()
            .map(|(name, value)| (name.to_owned(), value.to_vec()))
            .collect();
        assert_eq!(seen, model, "step {step}");
        assert_eq!(headers.len(), model.len());
        let first = model
            .iter()
            .find(|(field, _)| field == "x-b")
            .map(|(_, value)| value.as_slice());
        assert_eq!(headers.get("x-B"), first);
        assert_eq!(headers.clone(), headers);
    }
}

#[test]
fn headers_refuse_more_than_their_bounds() {
    let mut headers = anon_rpc::Headers::new();
    for index in 0..100 {
        headers.append(&format!("x-{index}"), "v").unwrap();
    }
    assert_eq!(
        headers.append("x-last", "v").unwrap_err().code(),
        ErrorCode::TooLarge
    );
    let mut headers = anon_rpc::Headers::new();
    headers.append("x-big", vec![b'a'; 60 * 1024]).unwrap();
    assert_eq!(
        headers
            .append("x-more", vec![b'a'; 5 * 1024])
            .unwrap_err()
            .code(),
        ErrorCode::TooLarge
    );
    assert_eq!(
        headers.append("bad name", "v").unwrap_err().code(),
        ErrorCode::Unsupported
    );
    assert_eq!(
        headers.append("x-bad", "a\nb").unwrap_err().code(),
        ErrorCode::Unsupported
    );
}

#[cfg(all(unix, feature = "tor"))]
#[test]
fn workers_share_a_tor_client_exactly_when_their_directories_resolve_alike() {
    use anon_rpc::{TorConfig, vectors::same_tor_client};

    let root = std::env::temp_dir().join(format!("anon-rpc-client-keys-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("real/state")).unwrap();
    std::os::unix::fs::symlink(root.join("real"), root.join("link")).unwrap();
    let pair = |state: &str| TorConfig {
        state_dir: root.join(state),
        cache_dir: root.join("cache"),
    };
    let relative = std::path::absolute(".").unwrap();
    let cases = [
        ("real/state", "real/./state", true),
        ("real/state", "real/state/", true),
        ("real/state", "real//state", true),
        ("real/state", "link/state", true),
        ("real/state", "missing/../real/state", true),
        ("real/state", "real/missing/../state", true),
        ("state", "link/../state", true),
        ("real/new", "link/new", true),
        ("real/state", "real/other", false),
        ("real/state", "state", false),
    ];
    for (first, second, shared) in cases {
        let answer = same_tor_client(pair(first), pair(second)).unwrap();
        assert_eq!(answer, shared, "{first} and {second}");
    }
    std::fs::create_dir_all(root.join("cache")).unwrap();
    std::fs::create_dir_all(root.join("real/other")).unwrap();
    for (first, second, shared) in cases {
        let answer = same_tor_client(pair(first), pair(second)).unwrap();
        assert_eq!(
            answer, shared,
            "{first} and {second}, both directories made"
        );
    }
    let near = TorConfig {
        state_dir: "anon-rpc-missing-state".into(),
        cache_dir: root.join("cache"),
    };
    let far = TorConfig {
        state_dir: relative.join("anon-rpc-missing-state"),
        cache_dir: root.join("cache"),
    };
    assert!(same_tor_client(near, far).unwrap(), "a relative path");
    std::fs::remove_dir_all(&root).unwrap();
}

#[cfg(feature = "tor")]
const TOR_ERRORS: &str = include_str!("../src/tests/fixtures/tor-errors.json");

#[cfg(feature = "tor")]
#[test]
fn tor_failures_keep_the_errors_captured_before_other_networks() {
    use anon_rpc::vectors::failure_error;
    use anon_rpc_tor::kind::Kind;
    use anon_rpc_tor_native::Failure;

    let mut failures: Vec<Failure> = Kind::ALL
        .iter()
        .map(|&kind| Failure::Tor {
            kind,
            detail: "detail".into(),
        })
        .collect();
    failures.extend([
        Failure::Closed,
        Failure::Full("STREAMS_MAX"),
        Failure::NoDirectory,
        Failure::Net(poll_loop::NetError::Refused),
        Failure::Net(poll_loop::NetError::Timeout),
    ]);
    let actual: Vec<String> = failures
        .iter()
        .map(|failure| {
            let error = failure_error(failure);
            let code = error.code().as_str();
            format!("{code}|{error}|{:?}", error.details())
        })
        .collect();
    let fixture: Value = json::from_str(TOR_ERRORS).unwrap();
    let expected: Vec<&str> = fixture
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row.as_str().unwrap())
        .collect();
    assert_eq!(actual, expected);
}

#[cfg(feature = "nym")]
#[test]
fn every_nym_failure_has_a_code_and_names_its_kind() {
    use anon_rpc::vectors::nym_error;
    use anon_rpc_nym_native::{Failure, Kind};

    for &kind in Kind::ALL {
        let error = nym_error(&Failure::Nym {
            kind,
            detail: "detail".into(),
        });
        let code = match kind {
            Kind::ClientLimit => ErrorCode::QueueFull,
            Kind::PersistentStateAccessFailed => ErrorCode::PermissionDenied,
            _ => ErrorCode::NetworkError,
        };
        assert_eq!(error.code, code, "{kind:?}");
        assert_eq!(error.kind.as_deref(), Some(kind.name()));
        assert!(!error.obsolete && !error.corrupted());
        assert!(error.message.contains("detail"));
    }
    for (failure, code) in [
        (Failure::Closed, ErrorCode::Closed),
        (Failure::Full("STREAMS_MAX"), ErrorCode::QueueFull),
        (Failure::NoDirectory, ErrorCode::PermissionDenied),
        (Failure::ClientsOutOfRange, ErrorCode::Unsupported),
        (
            Failure::Net(poll_loop::NetError::Refused),
            ErrorCode::NetworkError,
        ),
    ] {
        assert_eq!(nym_error(&failure).code, code, "{failure:?}");
    }
}

#[cfg(feature = "nym")]
#[test]
fn workers_share_a_nym_client_exactly_when_their_settings_are_equal() {
    use anon_rpc::{NymConfig, NymCover, vectors::same_nym_client};

    let root = std::env::temp_dir().join(format!("anon-rpc-nym-keys-{}", std::process::id()));
    let config = || NymConfig {
        state_dir: root.join("state"),
        cache_dir: root.join("cache"),
        ..NymConfig::default()
    };
    let moved = NymConfig {
        cache_dir: root.join("other"),
        ..config()
    };
    let fewer = NymConfig {
        max_clients: 1,
        ..config()
    };
    let reduced = NymConfig {
        cover: NymCover::Reduced,
        ..config()
    };
    assert!(!same_nym_client(config(), reduced).unwrap(), "the cover");
    assert!(same_nym_client(config(), config()).unwrap(), "equal");
    assert!(!same_nym_client(config(), moved).unwrap(), "the directory");
    assert!(!same_nym_client(config(), fewer).unwrap(), "the limit");
    let _ = std::fs::remove_dir_all(&root);
}

#[cfg(feature = "nox")]
#[test]
fn every_nox_failure_has_a_code_and_names_its_kind() {
    use anon_rpc::vectors::nox_error;
    use anon_rpc_nox_native::{Failure, Kind};

    for &kind in Kind::ALL {
        let error = nox_error(&Failure::Nox {
            kind,
            detail: "detail".into(),
        });
        let code = match kind {
            Kind::ClientLimit => ErrorCode::QueueFull,
            _ => ErrorCode::NetworkError,
        };
        assert_eq!(error.code, code, "{kind:?}");
        assert_eq!(error.kind.as_deref(), Some(kind.name()));
        assert!(!error.obsolete && !error.corrupted());
        assert!(error.message.contains("detail"));
    }
    for (failure, code) in [
        (Failure::Closed, ErrorCode::Closed),
        (Failure::Full("STREAMS_MAX"), ErrorCode::QueueFull),
        (Failure::NoDirectory, ErrorCode::PermissionDenied),
        (Failure::ClientsOutOfRange, ErrorCode::Unsupported),
        (
            Failure::Net(poll_loop::NetError::Refused),
            ErrorCode::NetworkError,
        ),
    ] {
        assert_eq!(nox_error(&failure).code, code, "{failure:?}");
    }
}

#[cfg(feature = "nox")]
#[test]
fn workers_share_a_nox_client_exactly_when_their_settings_are_equal() {
    use anon_rpc::{NoxConfig, vectors::same_nox_client};

    let root = std::env::temp_dir().join(format!("anon-rpc-nox-keys-{}", std::process::id()));
    let config = || NoxConfig {
        state_dir: root.join("state"),
        cache_dir: root.join("cache"),
        ..NoxConfig::default()
    };
    let moved = NoxConfig {
        cache_dir: root.join("other"),
        ..config()
    };
    let fewer = NoxConfig {
        max_clients: 1,
        ..config()
    };
    assert!(same_nox_client(config(), config()).unwrap(), "equal");
    assert!(!same_nox_client(config(), moved).unwrap(), "the directory");
    assert!(!same_nox_client(config(), fewer).unwrap(), "the limit");
    let _ = std::fs::remove_dir_all(&root);
}
