use std::{
    io::{Read as _, Write as _},
    net::TcpListener,
    ptr,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};

use super::{
    ANON_RPC_STATUS_CANCELLED, ANON_RPC_STATUS_CLOSED, ANON_RPC_STATUS_INVALID_HANDLE,
    ANON_RPC_STATUS_OK, ANON_RPC_STATUS_QUEUE_FULL, ANON_RPC_STATUS_UNSUPPORTED, AnonRpcStatus,
    PROMPTLY, SHORTLY, STREAMING, Value, anon_rpc_body_cancel, anon_rpc_body_free,
    anon_rpc_body_notify, anon_rpc_body_try_read, anon_rpc_operation_cancel,
    anon_rpc_operation_free, anon_rpc_operation_notify, anon_rpc_queue_close, anon_rpc_queue_free,
    anon_rpc_queue_new, anon_rpc_queue_wait, anon_rpc_worker_free, anon_rpc_worker_ready,
    direct_worker, empty, fetch, hold, json, mpsc, promptly, read, response_body, serve, thread,
    url, wait,
};

const TOKENS_MAX: usize = 64;

fn queue() -> u64 {
    let (mut queue, mut error) = (0, empty());
    let status = unsafe { anon_rpc_queue_new(&raw mut queue, &raw mut error) };
    assert_eq!(status, ANON_RPC_STATUS_OK, "{}", json(error));
    queue
}

fn notify(operation: u64, queue: u64, token: u64) -> (AnonRpcStatus, Value) {
    let mut error = empty();
    let status = unsafe { anon_rpc_operation_notify(operation, queue, token, &raw mut error) };
    (status, json(error))
}

fn notify_body(body: u64, queue: u64, token: u64) -> (AnonRpcStatus, Value) {
    let mut error = empty();
    let status = unsafe { anon_rpc_body_notify(body, queue, token, &raw mut error) };
    (status, json(error))
}

fn take(queue: u64, timeout_ms: u32) -> (AnonRpcStatus, Vec<u64>, Value) {
    let mut tokens = [0; TOKENS_MAX];
    let (mut len, mut error) = (0, empty());
    let status = unsafe {
        anon_rpc_queue_wait(
            queue,
            tokens.as_mut_ptr(),
            tokens.len(),
            timeout_ms,
            &raw mut len,
            &raw mut error,
        )
    };
    (status, tokens[..len].to_vec(), json(error))
}

fn take_all(queue: u64, count: usize) -> Vec<u64> {
    let mut taken = Vec::new();
    let started = Instant::now();
    while taken.len() < count {
        assert!(started.elapsed() < PROMPTLY, "{taken:?} of {count} tokens");
        let (status, tokens, error) = take(queue, 100);
        assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
        taken.extend(tokens);
    }
    taken.sort_unstable();
    taken
}

fn ready_operation(worker: u64) -> u64 {
    let mut operation = 0;
    assert_eq!(
        unsafe { anon_rpc_worker_ready(worker, &raw mut operation) },
        ANON_RPC_STATUS_OK
    );
    operation
}

#[test]
fn a_finished_operation_posts_its_token_and_waits_without_blocking() {
    let (worker, queue) = (direct_worker(), queue());
    let operation = ready_operation(worker);
    assert_eq!(notify(operation, queue, 7).0, ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 1), [7]);
    assert_eq!(wait(operation), (ANON_RPC_STATUS_OK, Value::Null));

    assert_eq!(notify(operation, queue, 8).0, ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 1), [8]);
    assert_eq!(take(queue, 0).0, ANON_RPC_STATUS_OK);

    anon_rpc_operation_free(operation);
    assert_eq!(anon_rpc_queue_free(queue), ANON_RPC_STATUS_OK);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_notify_that_finds_its_result_in_hand_posts_before_it_returns() {
    const ROUNDS: u64 = 20;
    let (worker, queue) = (direct_worker(), queue());
    for token in 0..ROUNDS {
        let operation = ready_operation(worker);
        thread::sleep(SHORTLY);
        assert_eq!(notify(operation, queue, token).0, ANON_RPC_STATUS_OK);
        assert_eq!(take(queue, 0).1, [token], "the operation's token");
        assert_eq!(wait(operation), (ANON_RPC_STATUS_OK, Value::Null));
        anon_rpc_operation_free(operation);
    }
    for token in ROUNDS..2 * ROUNDS {
        let operation = fetch(
            worker,
            &url(hold(b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok")),
        );
        let body = response_body(operation);
        anon_rpc_operation_free(operation);
        thread::sleep(SHORTLY);
        assert_eq!(notify_body(body, queue, token).0, ANON_RPC_STATUS_OK);
        assert_eq!(take(queue, 0).1, [token], "the body's token");
        assert_eq!(read(body).1, b"ok");
        anon_rpc_body_free(body);
    }
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
}

fn held_server(released: Arc<AtomicBool>) -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    thread::spawn(move || {
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let released = released.clone();
            thread::spawn(move || {
                let mut head = Vec::new();
                let mut byte = [0];
                while !head.ends_with(b"\r\n\r\n") && stream.read(&mut byte).unwrap_or(0) == 1 {
                    head.push(byte[0]);
                }
                while !released.load(Ordering::Acquire) {
                    thread::sleep(Duration::from_millis(5));
                }
                let _ = stream.write_all(
                    b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\nconnection: close\r\n\r\nok",
                );
            });
        }
    });
    port
}

#[test]
fn one_thread_serves_sixty_held_fetches() {
    const FETCHES: u64 = 60;
    let released = Arc::new(AtomicBool::new(false));
    let port = held_server(released.clone());
    let (worker, queue) = (direct_worker(), queue());
    let operations: Vec<u64> = (0..FETCHES).map(|_| fetch(worker, &url(port))).collect();
    for (token, operation) in (100..).zip(&operations) {
        assert_eq!(notify(*operation, queue, token).0, ANON_RPC_STATUS_OK);
    }
    assert_eq!(take(queue, 50).1, Vec::<u64>::new());
    released.store(true, Ordering::Release);
    let expected: Vec<u64> = (100..100 + FETCHES).collect();
    assert_eq!(take_all(queue, operations.len()), expected);
    for operation in operations {
        let body = response_body(operation);
        assert_eq!(read(body).1, b"ok");
        anon_rpc_body_free(body);
        anon_rpc_operation_free(operation);
    }
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_cancelled_or_freed_operation_still_posts_once() {
    let port = hold(b"");
    let (worker, queue) = (direct_worker(), queue());
    let cancelled = fetch(worker, &url(port));
    let freed = fetch(worker, &url(port));
    assert_eq!(notify(cancelled, queue, 1).0, ANON_RPC_STATUS_OK);
    assert_eq!(notify(freed, queue, 2).0, ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_operation_cancel(cancelled), ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_operation_free(freed), ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 2), [1, 2]);
    assert_eq!(wait(cancelled).0, ANON_RPC_STATUS_CANCELLED);
    assert_eq!(wait(freed).0, ANON_RPC_STATUS_INVALID_HANDLE);
    assert_eq!(take(queue, 0).1, Vec::<u64>::new());
    anon_rpc_operation_free(cancelled);
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_notify_that_fails_posts_nothing() {
    let (worker, queue) = (direct_worker(), queue());
    let operation = ready_operation(worker);
    assert_eq!(notify(u64::MAX, queue, 1).0, ANON_RPC_STATUS_INVALID_HANDLE);
    assert_eq!(
        notify(operation, worker, 2).0,
        ANON_RPC_STATUS_INVALID_HANDLE
    );
    assert_eq!(
        notify(operation, operation, 3).0,
        ANON_RPC_STATUS_INVALID_HANDLE
    );
    assert_eq!(
        notify_body(operation, queue, 4).0,
        ANON_RPC_STATUS_INVALID_HANDLE
    );
    assert_eq!(take(queue, 0).1, Vec::<u64>::new());
    anon_rpc_operation_free(operation);
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_queue_refuses_tokens_past_its_bound() {
    let (worker, queue) = (direct_worker(), queue());
    let operation = ready_operation(worker);
    assert_eq!(wait(operation).0, ANON_RPC_STATUS_OK);
    let bound = u64::from(crate::queue::QUEUE_PENDING_MAX);
    for token in 0..bound {
        assert_eq!(notify(operation, queue, token).0, ANON_RPC_STATUS_OK);
    }
    let (status, error) = notify(operation, queue, bound);
    assert_eq!(status, ANON_RPC_STATUS_QUEUE_FULL);
    assert_eq!(error["code"], "queue-full");
    let mut taken = 0;
    // Bound: each pass takes at least one of the `bound` posted tokens.
    while taken < bound {
        let (status, tokens, _) = take(queue, 0);
        assert_eq!(status, ANON_RPC_STATUS_OK);
        assert_ne!(tokens, Vec::<u64>::new());
        taken += tokens.len() as u64;
    }
    assert_eq!(notify(operation, queue, bound).0, ANON_RPC_STATUS_OK);
    anon_rpc_operation_free(operation);
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_wait_returns_empty_at_its_timeout() {
    let queue = queue();
    let started = Instant::now();
    assert_eq!(
        take(queue, 50),
        (ANON_RPC_STATUS_OK, Vec::new(), Value::Null)
    );
    assert!(started.elapsed().as_millis() >= 50);
    anon_rpc_queue_free(queue);
}

#[test]
fn closing_a_queue_wakes_its_waiter_and_refuses_new_tokens() {
    let port = hold(b"");
    let (worker, queue) = (direct_worker(), queue());
    let operation = fetch(worker, &url(port));
    assert_eq!(notify(operation, queue, 1).0, ANON_RPC_STATUS_OK);
    let waiter = thread::spawn(move || take(queue, u32::MAX));
    thread::sleep(SHORTLY);
    assert_eq!(take(queue, 0).0, ANON_RPC_STATUS_UNSUPPORTED);
    assert_eq!(anon_rpc_queue_close(queue), ANON_RPC_STATUS_OK);
    let (status, tokens, error) = promptly(move || waiter.join().unwrap());
    assert_eq!(
        (status, tokens),
        (ANON_RPC_STATUS_CLOSED, Vec::new()),
        "{error}"
    );
    assert_eq!(error["code"], "closed");
    assert_eq!(notify(operation, queue, 2).0, ANON_RPC_STATUS_CLOSED);

    assert_eq!(anon_rpc_operation_cancel(operation), ANON_RPC_STATUS_OK);
    let started = Instant::now();
    // Bound: the cancelled operation posts once, before PROMPTLY passes.
    loop {
        let (status, tokens, _) = take(queue, 10);
        if status == ANON_RPC_STATUS_OK && tokens == [1] {
            break;
        }
        assert_eq!(status, ANON_RPC_STATUS_CLOSED);
        assert!(started.elapsed() < PROMPTLY);
    }
    assert_eq!(take(queue, u32::MAX).0, ANON_RPC_STATUS_CLOSED);
    anon_rpc_operation_free(operation);
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
}

fn wait_after_close(canary: Option<&'static str>) -> [(AnonRpcStatus, Vec<u64>); 2] {
    let port = hold(b"");
    let (worker, queue) = (direct_worker(), queue());
    let operation = fetch(worker, &url(port));
    assert_eq!(notify(operation, queue, 1).0, ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_queue_close(queue), ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_operation_free(operation), ANON_RPC_STATUS_OK);
    crate::queue::CANARY.set(canary);
    let waits = [take(queue, 0), take(queue, 0)].map(|(status, tokens, _)| (status, tokens));
    crate::queue::CANARY.set(None);
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
    waits
}

#[test]
fn a_wait_after_close_returns_a_token_posted_after_the_close() {
    let closed = (ANON_RPC_STATUS_CLOSED, Vec::new());
    assert_eq!(
        wait_after_close(None),
        [(ANON_RPC_STATUS_OK, vec![1]), closed.clone()]
    );
    let hidden = wait_after_close(Some("queue-close-hides-later-tokens"));
    assert_eq!(
        hidden[0], closed,
        "the canary hides the token behind the close"
    );
}

#[test]
fn freeing_a_queue_wakes_its_waiter_and_leaves_operations_whole() {
    let port = hold(b"");
    let (worker, queue) = (direct_worker(), queue());
    let operation = fetch(worker, &url(port));
    assert_eq!(notify(operation, queue, 1).0, ANON_RPC_STATUS_OK);
    let waiter = thread::spawn(move || take(queue, u32::MAX));
    thread::sleep(SHORTLY);
    assert_eq!(anon_rpc_queue_free(queue), ANON_RPC_STATUS_OK);
    assert_eq!(
        promptly(move || waiter.join().unwrap()).0,
        ANON_RPC_STATUS_CLOSED
    );
    assert_eq!(take(queue, 0).0, ANON_RPC_STATUS_INVALID_HANDLE);
    assert_eq!(anon_rpc_queue_close(queue), ANON_RPC_STATUS_INVALID_HANDLE);
    assert_eq!(anon_rpc_operation_cancel(operation), ANON_RPC_STATUS_OK);
    assert_eq!(
        promptly(move || wait(operation)).0,
        ANON_RPC_STATUS_CANCELLED
    );
    anon_rpc_operation_free(operation);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_body_posts_when_bytes_arrive_and_reads_without_blocking() {
    let (rest, on_rest) = mpsc::channel::<()>();
    let port = serve(move |mut stream| {
        stream.write_all(STREAMING).unwrap();
        stream.write_all(b"5\r\nfirst\r\n").unwrap();
        on_rest.recv().unwrap();
        stream.write_all(b"4\r\nrest\r\n0\r\n\r\n").unwrap();
    });
    let (worker, queue) = (direct_worker(), queue());
    let operation = fetch(worker, &url(port));
    let body = response_body(operation);
    anon_rpc_operation_free(operation);

    assert_eq!(notify_body(body, queue, 1).0, ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 1), [1]);
    assert_eq!(read(body).1, b"first");
    assert_eq!(notify_body(body, queue, 2).0, ANON_RPC_STATUS_OK);
    assert_eq!(take(queue, 50).1, Vec::<u64>::new());
    rest.send(()).unwrap();
    assert_eq!(take_all(queue, 1), [2]);
    assert_eq!(read(body).1, b"rest");
    assert_eq!(notify_body(body, queue, 3).0, ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 1), [3]);
    assert_eq!(read(body), (ANON_RPC_STATUS_OK, Vec::new(), Value::Null));

    anon_rpc_body_free(body);
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
}

fn try_read(body: u64) -> (AnonRpcStatus, Option<Vec<u8>>, Value) {
    let mut buffer = [0; 1024];
    let (mut len, mut ready, mut error) = (0, 0, empty());
    let status = unsafe {
        anon_rpc_body_try_read(
            body,
            buffer.as_mut_ptr(),
            buffer.len(),
            &raw mut len,
            &raw mut ready,
            &raw mut error,
        )
    };
    let read = (ready == 1).then(|| buffer[..len].to_vec());
    (status, read, json(error))
}

#[test]
fn a_try_read_takes_bytes_in_hand_and_never_blocks() {
    let (rest, on_rest) = mpsc::channel::<()>();
    let port = serve(move |mut stream| {
        stream.write_all(STREAMING).unwrap();
        stream.write_all(b"5\r\nfirst\r\n").unwrap();
        on_rest.recv().unwrap();
        stream.write_all(b"4\r\nrest\r\n0\r\n\r\n").unwrap();
    });
    let (worker, queue) = (direct_worker(), queue());
    let operation = fetch(worker, &url(port));
    let body = response_body(operation);
    anon_rpc_operation_free(operation);

    assert_eq!(notify_body(body, queue, 1).0, ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 1), [1]);
    assert_eq!(try_read(body).1.as_deref(), Some(&b"first"[..]));
    let started = Instant::now();
    assert_eq!(try_read(body), (ANON_RPC_STATUS_OK, None, Value::Null));
    assert!(started.elapsed() < SHORTLY, "a try read returns at once");
    rest.send(()).unwrap();
    assert_eq!(notify_body(body, queue, 2).0, ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 1), [2]);
    assert_eq!(try_read(body).1.as_deref(), Some(&b"rest"[..]));
    assert_eq!(notify_body(body, queue, 3).0, ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 1), [3]);
    assert_eq!(
        try_read(body),
        (ANON_RPC_STATUS_OK, Some(Vec::new()), Value::Null)
    );

    anon_rpc_body_cancel(body);
    let (status, read, error) = try_read(body);
    assert_eq!((status, read), (ANON_RPC_STATUS_CANCELLED, None), "{error}");
    anon_rpc_body_free(body);
    assert_eq!(try_read(body).0, ANON_RPC_STATUS_INVALID_HANDLE);
    let (mut len, mut error) = (0, empty());
    let null_ready = unsafe {
        anon_rpc_body_try_read(
            body,
            [0u8; 1].as_mut_ptr(),
            1,
            &raw mut len,
            ptr::null_mut(),
            &raw mut error,
        )
    };
    assert_eq!(null_ready, ANON_RPC_STATUS_UNSUPPORTED, "{}", json(error));
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_cancelled_or_freed_body_still_posts_once() {
    let (worker, queue) = (direct_worker(), queue());
    let bodies: Vec<u64> = (0..2)
        .map(|_| response_body(fetch(worker, &url(hold(STREAMING)))))
        .collect();
    assert_eq!(notify_body(bodies[0], queue, 1).0, ANON_RPC_STATUS_OK);
    assert_eq!(notify_body(bodies[1], queue, 2).0, ANON_RPC_STATUS_OK);
    assert_eq!(take(queue, 50).1, Vec::<u64>::new());
    assert_eq!(anon_rpc_body_cancel(bodies[0]), ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_body_free(bodies[1]), ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 2), [1, 2]);
    assert_eq!(read(bodies[0]).0, ANON_RPC_STATUS_CANCELLED);
    assert_eq!(read(bodies[1]).0, ANON_RPC_STATUS_INVALID_HANDLE);
    assert_eq!(notify_body(bodies[0], queue, 3).0, ANON_RPC_STATUS_OK);
    assert_eq!(take_all(queue, 1), [3]);
    anon_rpc_body_free(bodies[0]);
    anon_rpc_queue_free(queue);
    anon_rpc_worker_free(worker);
}

#[test]
fn a_wait_needs_room_and_a_length_pointer() {
    let queue = queue();
    let mut tokens = [0u64; 1];
    let (mut len, mut error) = (9, empty());
    let status = unsafe {
        anon_rpc_queue_wait(
            queue,
            tokens.as_mut_ptr(),
            0,
            0,
            &raw mut len,
            &raw mut error,
        )
    };
    assert_eq!((status, len), (ANON_RPC_STATUS_UNSUPPORTED, 0));
    assert_eq!(json(error)["code"], "unsupported");
    let status = unsafe {
        anon_rpc_queue_wait(
            queue,
            tokens.as_mut_ptr(),
            1,
            0,
            ptr::null_mut(),
            ptr::null_mut(),
        )
    };
    assert_eq!(status, ANON_RPC_STATUS_UNSUPPORTED);
    anon_rpc_queue_free(queue);
}
