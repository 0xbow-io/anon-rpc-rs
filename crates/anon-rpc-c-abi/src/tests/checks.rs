use super::{
    ADDRESS, ANON_RPC_INIT_BUNDLE, ANON_RPC_INIT_POOL, ANON_RPC_INIT_REPLACING,
    ANON_RPC_INIT_SPECIFIER, ANON_RPC_INIT_TOR, ANON_RPC_STATUS_OK, ANON_RPC_STATUS_UNSUPPORTED,
    AnonRpcStatus, BUNDLE, Value, anon_rpc_init_check, anon_rpc_pool_new,
    anon_rpc_worker_replacing, anon_rpc_worker_tor, empty, from_bundle, json, new_worker,
    start_create, tor_start,
};

fn check(kind: u32, init: &str) -> (AnonRpcStatus, Value) {
    let mut error = empty();
    let status = unsafe { anon_rpc_init_check(kind, init.as_ptr(), init.len(), &raw mut error) };
    (status, json(error))
}

fn construct(kind: u32, init: &str) -> (AnonRpcStatus, Value) {
    match kind {
        ANON_RPC_INIT_TOR => {
            let (mut worker, mut error) = (0, empty());
            let status = unsafe {
                anon_rpc_worker_tor(init.as_ptr(), init.len(), &raw mut worker, &raw mut error)
            };
            (status, json(error))
        }
        ANON_RPC_INIT_SPECIFIER => {
            let (status, _, _, error) = new_worker(init);
            (status, error)
        }
        ANON_RPC_INIT_BUNDLE => {
            let (status, _, error) = from_bundle(BUNDLE, init);
            (status, error)
        }
        _ => {
            let create = if kind == ANON_RPC_INIT_POOL {
                anon_rpc_pool_new
            } else {
                anon_rpc_worker_replacing
            };
            let (status, _, _, error) = start_create(create, "", init);
            (status, error)
        }
    }
}

#[test]
fn a_check_fails_as_its_constructor_does() {
    let specifier = format!(r#"{{"address":"{ADDRESS}","specifier_chain_id":1}}"#);
    let pinned = format!(r#"{{"start":{{"specifier":{specifier}}},"max_workers":2}}"#);
    let bundle = r#"{"start":{"bundle":{}}}"#;
    for (kind, init) in [
        (ANON_RPC_INIT_TOR, r#"{"state":"/"}"#),
        (ANON_RPC_INIT_SPECIFIER, r#"{"address":"0x12"}"#),
        (ANON_RPC_INIT_SPECIFIER, &specifier),
        (ANON_RPC_INIT_BUNDLE, r#"{"config":{"undefined":true}}"#),
        (ANON_RPC_INIT_REPLACING, bundle),
        (ANON_RPC_INIT_POOL, &pinned),
        (ANON_RPC_INIT_REPLACING, r#"{"start":{}}"#),
        (
            ANON_RPC_INIT_REPLACING,
            r#"{"start":{"tor":{}},"call_timeout_ms":-1}"#,
        ),
        (
            ANON_RPC_INIT_POOL,
            r#"{"start":{"tor":{}},"max_workers":0.5}"#,
        ),
        (
            ANON_RPC_INIT_POOL,
            r#"{"start":{"tor":{}},"max_workers":1,"spare":2}"#,
        ),
        (
            ANON_RPC_INIT_POOL,
            r#"{"start":{"specifier":{"address":"0x12"}},"max_workers":1}"#,
        ),
    ] {
        let constructed = construct(kind, init);
        assert_eq!(
            constructed.0, ANON_RPC_STATUS_UNSUPPORTED,
            "{init}: {}",
            constructed.1
        );
        assert_eq!(check(kind, init), constructed, "{init}");
    }
}

#[test]
fn a_check_passes_what_its_constructor_takes_and_starts_nothing() {
    let tor = tor_start();
    for (kind, init) in [
        (ANON_RPC_INIT_TOR, "{}".to_owned()),
        (
            ANON_RPC_INIT_REPLACING,
            format!(r#"{{"start":{tor},"call_timeout_ms":0.5}}"#),
        ),
        (
            ANON_RPC_INIT_POOL,
            format!(r#"{{"start":{tor},"max_workers":2,"spare":2}}"#),
        ),
    ] {
        assert_eq!(
            check(kind, &init),
            (ANON_RPC_STATUS_OK, Value::Null),
            "{init}"
        );
    }
}

#[test]
fn a_check_refuses_an_unknown_kind() {
    let (status, error) = check(5, "{}");
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED);
    assert_eq!(error["message"], "unknown init kind");
}

#[test]
fn every_tor_failure_reaches_c_with_the_code_and_kind_it_had() {
    use anon_rpc::{ErrorCode, vectors::failure_error};
    use anon_rpc_tor::kind::Kind;
    use anon_rpc_tor_native::Failure;

    let storage = [
        Kind::FsPermissions,
        Kind::PersistentStateAccessFailed,
        Kind::PersistentStateCorrupted,
        Kind::CacheAccessFailed,
        Kind::CacheCorrupted,
    ];
    let mut cases: Vec<(Failure, ErrorCode, Option<&str>)> = Kind::ALL
        .iter()
        .map(|&kind| {
            let code = if storage.contains(&kind) {
                ErrorCode::PermissionDenied
            } else {
                ErrorCode::NetworkError
            };
            let failure = Failure::Tor {
                kind,
                detail: "detail".into(),
            };
            (failure, code, Some(kind.name()))
        })
        .collect();
    cases.extend([
        (Failure::Closed, ErrorCode::Closed, None),
        (Failure::Full("STREAMS_MAX"), ErrorCode::QueueFull, None),
        (Failure::NoDirectory, ErrorCode::PermissionDenied, None),
        (
            Failure::Net(poll_loop::NetError::Refused),
            ErrorCode::NetworkError,
            None,
        ),
    ]);
    for (failure, code, kind) in cases {
        let rendered = crate::error::AbiError::from(failure_error(&failure)).json();
        let value: Value = serde_json::from_slice(&rendered).unwrap();
        assert_eq!(value["code"], code.as_str(), "{failure:?}");
        let details = kind.map(|kind| serde_json::json!({ "map": [["torKind", kind]] }));
        assert_eq!(value.get("details").cloned(), details, "{failure:?}");
    }
}
