use super::{
    ADDRESS, ANON_RPC_INIT_NOX, ANON_RPC_INIT_NYM, ANON_RPC_INIT_POOL, ANON_RPC_INIT_REPLACING,
    ANON_RPC_INIT_TOR, ANON_RPC_STATUS_OK, ANON_RPC_STATUS_UNSUPPORTED, AnonRpcStatus, Value,
    anon_rpc_init_check, anon_rpc_pool_new, anon_rpc_worker_nox, anon_rpc_worker_nym,
    anon_rpc_worker_replacing, anon_rpc_worker_tor, empty, json, json_create, tor_start,
};

fn check(kind: u32, init: &str) -> (AnonRpcStatus, Value) {
    let mut error = empty();
    let status = unsafe { anon_rpc_init_check(kind, init.as_ptr(), init.len(), &raw mut error) };
    (status, json(error))
}

fn construct(kind: u32, init: &str) -> (AnonRpcStatus, Value) {
    let create = match kind {
        ANON_RPC_INIT_TOR => anon_rpc_worker_tor,
        ANON_RPC_INIT_POOL => anon_rpc_pool_new,
        ANON_RPC_INIT_NYM => anon_rpc_worker_nym,
        ANON_RPC_INIT_NOX => anon_rpc_worker_nox,
        _ => anon_rpc_worker_replacing,
    };
    let (status, _, error) = json_create(create, init);
    (status, error)
}

#[test]
fn a_check_fails_as_its_constructor_does() {
    let specifier = format!(r#"{{"address":"{ADDRESS}","specifier_chain_id":1}}"#);
    let pinned = format!(r#"{{"start":{{"specifier":{specifier}}},"max_workers":2}}"#);
    let bundle = r#"{"start":{"bundle":{}}}"#;
    for (kind, init) in [
        (ANON_RPC_INIT_TOR, r#"{"state":"/"}"#),
        (ANON_RPC_INIT_NYM, r#"{"cover":"off"}"#),
        (ANON_RPC_INIT_NYM, r#"{"max_clients":0}"#),
        (ANON_RPC_INIT_NOX, r#"{"cover":"full"}"#),
        (ANON_RPC_INIT_NOX, r#"{"max_clients":1.5}"#),
        (ANON_RPC_INIT_REPLACING, r#"{"start":{"nym":{},"tor":{}}}"#),
        (
            ANON_RPC_INIT_POOL,
            r#"{"start":{"nox":{"max_clients":-1}},"max_workers":1}"#,
        ),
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
        (ANON_RPC_INIT_NYM, "{}".to_owned()),
        (
            ANON_RPC_INIT_NYM,
            r#"{"cover":"reduced","max_clients":1}"#.to_owned(),
        ),
        (ANON_RPC_INIT_NOX, "{}".to_owned()),
        (
            ANON_RPC_INIT_REPLACING,
            r#"{"start":{"nym":{"cover":"full"}}}"#.to_owned(),
        ),
        (
            ANON_RPC_INIT_POOL,
            r#"{"start":{"nox":{"max_clients":8}},"max_workers":2}"#.to_owned(),
        ),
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
    for kind in [1, 2, 7] {
        let (status, error) = check(kind, "{}");
        assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{kind}");
        assert_eq!(error["message"], "unknown init kind", "{kind}");
    }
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
        let value: Value = json::from_slice(&rendered).unwrap();
        assert_eq!(value["code"], code.as_str(), "{failure:?}");
        let details = kind.map(|kind| json::json!({ "map": [["torKind", kind]] }));
        assert_eq!(value.get("details").cloned(), details, "{failure:?}");
    }
}
