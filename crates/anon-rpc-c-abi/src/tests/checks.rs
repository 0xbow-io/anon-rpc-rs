use super::{
    ADDRESS, ANON_RPC_INIT_BUNDLE, ANON_RPC_INIT_POOL, ANON_RPC_INIT_REPLACING,
    ANON_RPC_INIT_SPECIFIER, ANON_RPC_INIT_TOR, ANON_RPC_STATUS_OK, ANON_RPC_STATUS_UNSUPPORTED,
    AnonRpcStatus, PASSTHROUGH, Value, anon_rpc_init_check, anon_rpc_pool_new,
    anon_rpc_worker_replacing, anon_rpc_worker_tor, bundle_start, empty, from_bundle, json,
    new_worker, start_create,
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
            let (status, _, error) = from_bundle(PASSTHROUGH, init);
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
    let hash = format!(r#"{{"address":"{ADDRESS}","expected_worker_hash":"0x12"}}"#);
    for (kind, init) in [
        (ANON_RPC_INIT_TOR, r#"{"state":"/"}"#),
        (ANON_RPC_INIT_SPECIFIER, r#"{"address":"0x12"}"#),
        (ANON_RPC_INIT_SPECIFIER, &hash),
        (ANON_RPC_INIT_BUNDLE, r#"{"config":{"number":"one"}}"#),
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
    let specifier = format!(r#"{{"address":"{ADDRESS}","specifier_chain_id":1}}"#);
    let bundle = bundle_start();
    for (kind, init) in [
        (ANON_RPC_INIT_TOR, "{}".to_owned()),
        (ANON_RPC_INIT_SPECIFIER, specifier.clone()),
        (
            ANON_RPC_INIT_BUNDLE,
            r#"{"config":{"undefined":true}}"#.to_owned(),
        ),
        (
            ANON_RPC_INIT_REPLACING,
            format!(r#"{{"start":{bundle},"call_timeout_ms":0.5}}"#),
        ),
        (
            ANON_RPC_INIT_POOL,
            format!(r#"{{"start":{{"specifier":{specifier}}},"max_workers":2,"spare":2}}"#),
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
