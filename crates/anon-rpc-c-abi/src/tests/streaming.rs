use std::io::{Read as _, Write as _};

use super::{
    ANON_RPC_BODY_NONE, ANON_RPC_BODY_STREAM, ANON_RPC_STATUS_CANCELLED, ANON_RPC_STATUS_CLOSED,
    ANON_RPC_STATUS_OK, ANON_RPC_STATUS_UNSUPPORTED, PROMPTLY, SHORTLY, STREAMING, Value,
    accept_log, anon_rpc_body_cancel, anon_rpc_body_free, anon_rpc_body_read,
    anon_rpc_operation_cancel, anon_rpc_operation_free, anon_rpc_request_body_finish,
    anon_rpc_request_body_free, anon_rpc_request_body_write, anon_rpc_worker_close,
    anon_rpc_worker_free, anon_rpc_worker_tor, direct_worker, empty, fetch, hold, json, mpsc,
    promptly, read, ready, response_body, serve, start_fetch, thread, url, wait,
};

#[test]
fn reads_a_streamed_response_before_it_ends() {
    let (rest, on_rest) = mpsc::channel::<()>();
    let port = serve(move |mut stream| {
        stream.write_all(STREAMING).unwrap();
        stream.write_all(b"5\r\nfirst\r\n").unwrap();
        on_rest.recv().unwrap();
        stream.write_all(b"4\r\nrest\r\n0\r\n\r\n").unwrap();
    });
    let worker = direct_worker();
    let operation = fetch(worker, &url(port));
    let body = response_body(operation);
    assert_eq!(anon_rpc_operation_free(operation), ANON_RPC_STATUS_OK);

    assert_eq!(read(body).1, b"first");
    rest.send(()).unwrap();
    assert_eq!(read(body).1, b"rest");
    assert_eq!(read(body), (ANON_RPC_STATUS_OK, Vec::new(), Value::Null));

    assert_eq!(anon_rpc_body_free(body), ANON_RPC_STATUS_OK);
    anon_rpc_worker_free(worker);
}

#[test]
fn streams_a_request_body_before_its_producer_finishes() {
    let (arrived, on_arrived) = mpsc::channel();
    let port = serve(move |mut stream| {
        let mut received = Vec::new();
        let mut signalled = false;
        while !received.ends_with(b"0\r\n\r\n") {
            let mut buffer = [0; 256];
            let n = stream.read(&mut buffer).unwrap();
            assert!(n > 0, "the client closed the request early");
            received.extend_from_slice(&buffer[..n]);
            if !signalled && received.windows(5).any(|w| w == b"hello") {
                arrived.send(()).unwrap();
                signalled = true;
            }
        }
        stream
            .write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")
            .unwrap();
    });
    let worker = direct_worker();
    let head = format!(r#"{{"method":"POST","url":"{}"}}"#, url(port));
    let (status, operation, writer, error) = start_fetch(worker, &head, ANON_RPC_BODY_STREAM, &[]);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    assert_ne!(writer, 0);

    let hello = b"hello";
    let mut error = empty();
    let status =
        unsafe { anon_rpc_request_body_write(writer, hello.as_ptr(), hello.len(), &raw mut error) };
    assert_eq!(status, ANON_RPC_STATUS_OK, "{}", json(error));
    on_arrived.recv_timeout(PROMPTLY).unwrap();

    assert_eq!(anon_rpc_request_body_finish(writer), ANON_RPC_STATUS_OK);
    let (status, head) = wait(operation);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{head}");
    assert_eq!(head["status"], 200);

    anon_rpc_request_body_free(writer);
    anon_rpc_body_free(head["body"].as_u64().unwrap());
    anon_rpc_operation_free(operation);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_write_after_its_fetch_failed_reports_the_failure() {
    let port = serve(|_| {});
    let worker = direct_worker();
    let head = format!(r#"{{"method":"POST","url":"{}"}}"#, url(port));
    let (status, operation, writer, error) = start_fetch(worker, &head, ANON_RPC_BODY_STREAM, &[]);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (failed, failure) = wait(operation);
    assert_ne!(failed, ANON_RPC_STATUS_OK);
    assert_ne!(failure["code"], "cancelled");

    for data in [&b"more"[..], &b""[..]] {
        let mut error = empty();
        let status = unsafe {
            anon_rpc_request_body_write(writer, data.as_ptr(), data.len(), &raw mut error)
        };
        assert_eq!(status, failed);
        assert_eq!(json(error)["code"], failure["code"]);
    }

    anon_rpc_request_body_free(writer);
    anon_rpc_operation_free(operation);
    anon_rpc_worker_free(worker);
}

#[test]
fn cancel_from_another_thread_wakes_a_blocked_wait_and_read() {
    let worker = direct_worker();

    let operation = fetch(worker, &url(hold(b"")));
    let canceller = thread::spawn(move || {
        thread::sleep(SHORTLY);
        anon_rpc_operation_cancel(operation)
    });
    let (status, error) = promptly(move || wait(operation));
    assert_eq!(status, ANON_RPC_STATUS_CANCELLED);
    assert_eq!(error["code"], "cancelled");
    assert_eq!(canceller.join().unwrap(), ANON_RPC_STATUS_OK);

    let streaming = fetch(worker, &url(hold(STREAMING)));
    let body = response_body(streaming);
    let canceller = thread::spawn(move || {
        thread::sleep(SHORTLY);
        anon_rpc_body_cancel(body)
    });
    let (status, _, error) = promptly(move || read(body));
    assert_eq!(status, ANON_RPC_STATUS_CANCELLED);
    assert_eq!(error["code"], "cancelled");
    assert_eq!(canceller.join().unwrap(), ANON_RPC_STATUS_OK);

    for handle in [operation, streaming] {
        anon_rpc_operation_free(handle);
    }
    anon_rpc_body_free(body);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_cancelled_body_serves_none_of_a_chunk_already_read_in_part() {
    let (done, on_done) = mpsc::channel::<()>();
    let port = serve(move |mut stream| {
        stream.write_all(STREAMING).unwrap();
        stream.write_all(b"5\r\nfirst\r\n").unwrap();
        on_done.recv().ok();
    });
    let worker = direct_worker();
    let operation = fetch(worker, &url(port));
    let body = response_body(operation);
    let mut byte = [0];
    let (mut len, mut error) = (0, empty());
    let status =
        unsafe { anon_rpc_body_read(body, byte.as_mut_ptr(), 1, &raw mut len, &raw mut error) };
    assert_eq!((status, len, byte), (ANON_RPC_STATUS_OK, 1, *b"f"));

    assert_eq!(anon_rpc_body_cancel(body), ANON_RPC_STATUS_OK);
    assert_eq!(read(body).0, ANON_RPC_STATUS_CANCELLED);

    done.send(()).unwrap();
    anon_rpc_body_free(body);
    anon_rpc_operation_free(operation);
    anon_rpc_worker_free(worker);
}

#[test]
fn close_fails_in_flight_operations_and_unread_bodies() {
    let worker = direct_worker();
    let pending = fetch(worker, &url(hold(b"")));
    let streaming = fetch(worker, &url(hold(STREAMING)));
    let body = response_body(streaming);
    let reader = thread::spawn(move || promptly(move || read(body)));

    let closer = thread::spawn(move || {
        thread::sleep(SHORTLY);
        anon_rpc_worker_close(worker)
    });
    let (status, error) = promptly(move || wait(pending));
    assert_eq!(status, ANON_RPC_STATUS_CLOSED, "{error}");
    assert_eq!(error["code"], "closed");
    let (status, _, error) = reader.join().unwrap();
    assert_eq!(status, ANON_RPC_STATUS_CLOSED, "{error}");
    assert_eq!(closer.join().unwrap(), ANON_RPC_STATUS_OK);

    let (status, error) = wait(fetch(worker, "http://127.0.0.1:1/"));
    assert_eq!(status, ANON_RPC_STATUS_CLOSED, "{error}");

    for handle in [pending, streaming] {
        anon_rpc_operation_free(handle);
    }
    anon_rpc_body_free(body);
    anon_rpc_worker_free(worker);
}

#[test]
fn accepts_logs_in_order_and_drains_them_after_close() {
    let worker = direct_worker();
    ready(worker);
    let (status, entry) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_OK);
    assert_eq!(
        entry,
        serde_json::json!({"level": "info", "args": ["Tor is ready"]})
    );

    let pending = accept_log(worker);
    let canceller = thread::spawn(move || {
        thread::sleep(SHORTLY);
        anon_rpc_operation_cancel(pending)
    });
    assert_eq!(promptly(move || wait(pending)).0, ANON_RPC_STATUS_CANCELLED);
    canceller.join().unwrap();

    anon_rpc_worker_close(worker);
    let (status, entry) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_OK);
    assert_eq!(entry["args"][0], "worker closed");
    let (status, error) = wait(accept_log(worker));
    assert_eq!(status, ANON_RPC_STATUS_CLOSED);
    assert_eq!(error["code"], "closed");

    anon_rpc_worker_free(worker);
}

#[test]
fn malformed_json_fails_without_echoing_its_content() {
    const SECRET: &str = "s3cr3t-a91f";
    let worker = direct_worker();
    let heads = [
        format!(r#"{{"url":"http://127.0.0.1:1/","token":"{SECRET}"}}"#),
        format!(r#"{{"url":"http://127.0.0.1:1/","headers":[["authorization","{SECRET}","x"]]}}"#),
        format!(r#"{{"url":"{SECRET}"#),
        format!(r#"{{"url":"not a url {SECRET}"}}"#),
    ];
    for head in heads {
        let (status, operation, _, error) = start_fetch(worker, &head, ANON_RPC_BODY_NONE, &[]);
        assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED, "{head}");
        assert_eq!(operation, 0);
        assert_eq!(error["code"], "unsupported");
        assert!(!error.to_string().contains(SECRET), "{error}");
    }

    let config = format!(r#"{{"state_dir":"/tmp","secret":"{SECRET}"}}"#);
    let (mut created, mut error) = (0, empty());
    let status = unsafe {
        anon_rpc_worker_tor(
            config.as_ptr(),
            config.len(),
            &raw mut created,
            &raw mut error,
        )
    };
    let error = json(error);
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED);
    assert!(!error.to_string().contains(SECRET), "{error}");

    anon_rpc_worker_free(worker);
}
