use super::{
    ADDRESS, ANON_RPC_STATUS_CLOSED, ANON_RPC_STATUS_INVALID_HANDLE, ANON_RPC_STATUS_OK,
    ANON_RPC_STATUS_UNSUPPORTED, PASSTHROUGH, TcpListener, Value, accept_log,
    anon_rpc_operation_free, anon_rpc_pool_close, anon_rpc_pool_free, anon_rpc_pool_new,
    anon_rpc_provider_free, anon_rpc_worker_free, anon_rpc_worker_ready, anon_rpc_worker_replacing,
    bundle_start, direct_worker, fetch_text, next_request, pool_group, promptly, respond_with,
    start_create, url, wait,
};

#[test]
fn a_replacing_worker_answers_after_a_failed_call() {
    let init = format!(r#"{{"start":{},"call_timeout_ms":5000}}"#, bundle_start());
    let (status, worker, provider, error) =
        start_create(anon_rpc_worker_replacing, PASSTHROUGH, &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_eq!(
        provider, 0,
        "only a specifier start reads through a provider"
    );

    let refused = TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    assert_ne!(fetch_text(worker, &url(refused)).0, ANON_RPC_STATUS_OK);
    let (status, text) = fetch_text(worker, &url(respond_with(b"ok")));
    assert_eq!((status, text), (ANON_RPC_STATUS_OK, Value::from("ok")));

    let (status, error) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{error}");
    assert_eq!(anon_rpc_worker_free(worker), ANON_RPC_STATUS_OK);
}

#[test]
fn a_replacing_specifier_worker_reads_through_one_provider_until_it_is_freed() {
    let init = format!(r#"{{"start":{{"specifier":{{"address":"{ADDRESS}"}}}}}}"#);
    let (status, worker, provider, error) = start_create(anon_rpc_worker_replacing, "", &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_ne!(provider, 0);
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_worker_ready(worker, &raw mut operation) },
        ANON_RPC_STATUS_OK
    );
    let (status, request) = next_request(provider);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{request}");
    assert_eq!(request["method"], "eth_call");

    anon_rpc_worker_free(worker);
    assert_eq!(promptly(move || wait(operation)).0, ANON_RPC_STATUS_CLOSED);
    assert_eq!(next_request(provider).0, ANON_RPC_STATUS_CLOSED);
    anon_rpc_operation_free(operation);
    anon_rpc_provider_free(provider);
}

#[test]
fn a_start_names_exactly_one_form_and_takes_bundle_bytes_only_for_a_bundle() {
    for (bundle, start) in [
        ("", r"{}"),
        ("", r#"{"tor":{},"bundle":{}}"#),
        (PASSTHROUGH, r#"{"tor":{}}"#),
    ] {
        let init = format!(r#"{{"start":{start}}}"#);
        let (status, worker, provider, error) =
            start_create(anon_rpc_worker_replacing, bundle, &init);
        assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{start}: {error}");
        assert_eq!((worker, provider), (0, 0));
    }
}

#[test]
fn a_pool_gives_each_key_one_group_and_closes_them_all() {
    let init = format!(r#"{{"start":{},"max_workers":2}}"#, bundle_start());
    let (status, pool, provider, error) = start_create(anon_rpc_pool_new, PASSTHROUGH, &init);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_eq!(provider, 0);

    let (status, a, error) = pool_group(pool, r#"{"key":"a"}"#);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (status, again, _) = pool_group(pool, r#"{"key":"a","idle_close_ms":60000}"#);
    assert_eq!(status, ANON_RPC_STATUS_OK);
    assert_ne!(a, again, "each call returns a handle of its own");
    let (status, text) = fetch_text(a, &url(respond_with(b"ok")));
    assert_eq!((status, text), (ANON_RPC_STATUS_OK, Value::from("ok")));

    anon_rpc_worker_free(a);
    let (status, text) = fetch_text(again, &url(respond_with(b"ok")));
    assert_eq!((status, text), (ANON_RPC_STATUS_OK, Value::from("ok")));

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
