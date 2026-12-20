use super::{
    ADDRESS, ANON_RPC_STATUS_CLOSED, ANON_RPC_STATUS_INVALID_HANDLE, ANON_RPC_STATUS_OK,
    ANON_RPC_STATUS_UNSUPPORTED, BUNDLE, accept_log, anon_rpc_pool_close, anon_rpc_pool_free,
    anon_rpc_pool_new, anon_rpc_worker_free, anon_rpc_worker_replacing, direct_worker, fetch_text,
    pool_group, respond_with, start_create, tor_start, url, wait,
};
use serde_json::Value;

#[test]
fn a_replacing_worker_starts_nothing_until_its_first_call() {
    let init = format!(r#"{{"start":{},"call_timeout_ms":5000}}"#, tor_start());
    let (status, worker, provider, error) = start_create(anon_rpc_worker_replacing, "", &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_eq!(provider, 0, "no start reads through a provider");
    let (status, error) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{error}");
    assert_eq!(anon_rpc_worker_free(worker), ANON_RPC_STATUS_OK);
}

#[test]
fn a_start_names_exactly_one_tor_form_and_takes_no_bundle_bytes() {
    let specifier = format!(r#"{{"specifier":{{"address":"{ADDRESS}"}}}}"#);
    for (bundle, start) in [
        ("", r"{}"),
        ("", r#"{"tor":{},"bundle":{}}"#),
        ("", r#"{"tor":{},"direct":true}"#),
        ("", r#"{"direct":false}"#),
        (BUNDLE, r#"{"direct":true}"#),
        (BUNDLE, r#"{"tor":{}}"#),
        (BUNDLE, r#"{"bundle":{}}"#),
        ("", &specifier),
    ] {
        let init = format!(r#"{{"start":{start}}}"#);
        let (status, worker, provider, error) =
            start_create(anon_rpc_worker_replacing, bundle, &init);
        assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{start}: {error}");
        assert_eq!((worker, provider), (0, 0));
    }
}

#[test]
fn a_direct_start_answers_from_this_device() {
    let init = r#"{"start":{"direct":true},"call_timeout_ms":5000}"#;
    let (status, worker, provider, error) = start_create(anon_rpc_worker_replacing, "", init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_eq!(provider, 0);
    let (status, body) = fetch_text(worker, &url(respond_with(b"ok")));
    assert_eq!((status, body), (ANON_RPC_STATUS_OK, Value::from("ok")));
    assert_eq!(anon_rpc_worker_free(worker), ANON_RPC_STATUS_OK);
}

#[test]
fn a_pool_gives_each_key_one_group_and_closes_them_all() {
    let init = format!(r#"{{"start":{},"max_workers":2}}"#, tor_start());
    let (status, pool, provider, error) = start_create(anon_rpc_pool_new, "", &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_eq!(provider, 0);

    let (status, a, error) = pool_group(pool, r#"{"key":"a"}"#);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (status, again, _) = pool_group(pool, r#"{"key":"a","idle_close_ms":60000}"#);
    assert_eq!(status, ANON_RPC_STATUS_OK);
    assert_ne!(a, again, "each call returns a handle of its own");
    anon_rpc_worker_free(a);

    assert_eq!(anon_rpc_pool_close(pool), ANON_RPC_STATUS_OK);
    assert_eq!(
        fetch_text(again, &url(respond_with(b"ok"))).0,
        ANON_RPC_STATUS_CLOSED
    );
    let (status, worker, error) = pool_group(pool, r#"{"key":"b"}"#);
    assert_eq!((status, worker), (ANON_RPC_STATUS_CLOSED, 0), "{error}");
    assert_eq!(anon_rpc_pool_free(pool), ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_pool_free(pool), ANON_RPC_STATUS_INVALID_HANDLE);
    anon_rpc_worker_free(again);
}

#[test]
fn a_pool_refuses_a_budget_it_cannot_keep() {
    for budget in [r#""max_workers":0"#, r#""max_workers":1,"spare":2"#] {
        let init = format!(r#"{{"start":{{"tor":{{}}}},{budget}}}"#);
        let (status, pool, _, error) = start_create(anon_rpc_pool_new, "", &init);
        assert_eq!(
            (status, pool),
            (ANON_RPC_STATUS_UNSUPPORTED, 0),
            "{budget}: {error}"
        );
    }
    let worker = direct_worker();
    let (status, _, _) = pool_group(worker, r#"{"key":"a"}"#);
    assert_eq!(status, ANON_RPC_STATUS_INVALID_HANDLE);
    anon_rpc_worker_free(worker);
}
