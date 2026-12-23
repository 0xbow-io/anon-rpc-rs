mod support;

use std::{
    collections::VecDeque,
    pin::Pin,
    sync::{Arc, Mutex},
    task::{Context, Poll},
};

use anon_rpc::{Body, BoxFuture, Error, ErrorCode};
use anon_rpc_wire::host::{Operation, RequestBody, ResponseBody};
use json::{Value, json};

fn vectors() -> Value {
    json::from_str(include_str!("../vectors/host.json")).unwrap()
}

fn cases<'a>(vectors: &'a Value, group: &str) -> &'a [Value] {
    let cases = vectors[group].as_array().unwrap();
    assert!(!cases.is_empty(), "{group} has no cases");
    cases
}

fn failure(error: &Error) -> Value {
    json!({"error": {"code": error.code().as_str(), "message": error.to_string()}})
}

struct Frames(VecDeque<Result<Vec<u8>, Error>>);

impl anon_rpc::Stream for Frames {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        Poll::Ready(self.0.pop_front())
    }
}

fn response_body(frames: &[Value]) -> ResponseBody {
    let chunks = frames
        .iter()
        .map(
            |frame| match (frame["data"].as_str(), frame["error"].as_str()) {
                (Some(data), None) => Ok(data.as_bytes().to_vec()),
                (None, Some(_)) => Err(Error::new(
                    ErrorCode::NetworkError,
                    "request body stream failed",
                )),
                _ => panic!("a frame is data or an error"),
            },
        )
        .collect();
    ResponseBody::new(Body::from_stream(Frames(chunks)))
}

#[test]
fn response_bodies() {
    let vectors = vectors();
    for case in cases(&vectors, "response_body") {
        let mut body = response_body(case["frames"].as_array().unwrap());
        let steps = case["steps"].as_array().unwrap();
        let outcomes: Vec<Value> = steps
            .iter()
            .map(|step| match step.as_str() {
                Some("read") => match support::block_on(body.next()) {
                    Ok(Some(chunk)) => json!({"chunk": String::from_utf8_lossy(&chunk)}),
                    Ok(None) => json!({"end": true}),
                    Err(error) => failure(&error),
                },
                Some("cancel") => {
                    body.cancel();
                    Value::Null
                }
                _ => panic!("{}: unknown step {step}", case["name"]),
            })
            .collect();
        assert_eq!(&Value::from(outcomes), &case["expect"], "{}", case["name"]);
    }
}

#[test]
fn request_bodies() {
    let vectors = vectors();
    for case in cases(&vectors, "request_body") {
        let (writer, body) = RequestBody::new();
        let read = std::thread::spawn(move || support::block_on(body.bytes()));
        let mut writer = Some(writer);
        for step in case["steps"].as_array().unwrap() {
            match (step.as_str(), step["write"].as_str(), writer.as_ref()) {
                (Some("finish"), _, Some(writer)) => writer.finish(),
                (Some("drop"), _, Some(_)) => writer = None,
                (None, Some(data), Some(writer)) => {
                    support::block_on(writer.write(data.as_bytes().to_vec())).unwrap();
                }
                _ => panic!("{}: unknown step {step}", case["name"]),
            }
        }
        let outcome = match read.join().unwrap() {
            Ok(collected) => json!({"data": String::from_utf8_lossy(&collected)}),
            Err(_) => json!({"error": true}),
        };
        assert_eq!(outcome, case["body"], "{}", case["name"]);
    }
}

#[test]
fn operations() {
    let vectors = vectors();
    for case in cases(&vectors, "operation") {
        let task = Arc::new(Mutex::new(None::<BoxFuture<'static, ()>>));
        let holder = task.clone();
        let mut operation = Operation::<bool, Error>::start(
            move |future| {
                *holder.lock().unwrap() = Some(future);
                Ok(())
            },
            async { Ok(true) },
        );
        let outcomes: Vec<Value> = case["steps"]
            .as_array()
            .unwrap()
            .iter()
            .map(|step| match step.as_str() {
                Some("cancel") => {
                    operation.cancel();
                    Value::Null
                }
                Some("run") => {
                    let future = task.lock().unwrap().take().unwrap();
                    support::block_on(future);
                    Value::Null
                }
                Some("finished") => {
                    support::block_on(operation.finished());
                    Value::Null
                }
                Some("take") => match operation.take() {
                    None => Value::Null,
                    Some(Ok(done)) => json!({"ok": done}),
                    Some(Err(error)) => json!({"error": error.code().as_str()}),
                },
                _ => panic!("{}: unknown step {step}", case["name"]),
            })
            .collect();
        assert_eq!(&Value::from(outcomes), &case["expect"], "{}", case["name"]);
    }
}

struct Silent;

impl anon_rpc::Stream for Silent {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        Poll::Pending
    }
}

const SHORTLY: std::time::Duration = std::time::Duration::from_millis(50);

#[test]
fn a_canceller_on_another_thread_wakes_a_blocked_read() {
    let mut body = ResponseBody::new(Body::from_stream(Silent));
    let canceller = body.canceller().unwrap();
    assert!(body.canceller().is_none());
    let cancelling = std::thread::spawn(move || {
        std::thread::sleep(SHORTLY);
        canceller.cancel();
        canceller.cancel();
    });
    let error = support::block_on(body.next()).unwrap_err();
    assert_eq!(error.code(), ErrorCode::Cancelled);
    assert_eq!(
        support::block_on(body.next()).unwrap_err().code(),
        ErrorCode::Cancelled
    );
    cancelling.join().unwrap();
}

#[test]
fn a_dropped_canceller_leaves_the_body_readable() {
    let mut body = response_body(&[json!({"data": "kept"})]);
    drop(body.canceller());
    let chunk = support::block_on(body.next()).unwrap();
    assert_eq!(chunk.as_deref(), Some(&b"kept"[..]));
    assert_eq!(support::block_on(body.next()).unwrap(), None);
}

#[test]
fn an_operation_cancelled_from_another_thread_settles_cancelled() {
    let (sender, task) = std::sync::mpsc::channel::<BoxFuture<'static, ()>>();
    let mut operation = Operation::<bool, Error>::start(
        move |future| {
            sender.send(future).unwrap();
            Ok(())
        },
        std::future::pending(),
    );
    let running = std::thread::spawn(move || support::block_on(task.recv().unwrap()));
    std::thread::sleep(SHORTLY);
    operation.cancel();
    running.join().unwrap();
    support::block_on(operation.finished());
    let outcome = operation.take().unwrap().unwrap_err();
    assert_eq!(outcome.code(), ErrorCode::Cancelled);
}

#[test]
fn an_operation_whose_task_is_dropped_settles_with_an_internal_error() {
    let mut operation = Operation::<bool, Error>::start(
        |future| {
            drop(future);
            Ok(())
        },
        async { Ok(true) },
    );
    support::block_on(operation.finished());
    let outcome = operation.take().unwrap().unwrap_err();
    assert_eq!(outcome.code(), ErrorCode::InternalError);
}

#[test]
fn an_operation_whose_loop_refuses_it_settles_with_the_refusal() {
    let mut operation = Operation::<bool, Error>::start(
        |_| Err(Error::new(ErrorCode::QueueFull, "the loop is full")),
        async { Ok(true) },
    );
    support::block_on(operation.finished());
    let outcome = operation.take().unwrap().unwrap_err();
    assert_eq!(outcome.code(), ErrorCode::QueueFull);
}

#[test]
fn finishing_on_another_thread_ends_a_waiting_body() {
    let (writer, body) = RequestBody::new();
    let reading = std::thread::spawn(move || support::block_on(body.bytes()));
    std::thread::sleep(SHORTLY);
    writer.finish();
    assert_eq!(reading.join().unwrap().unwrap(), b"");
}

#[test]
fn a_finish_behind_a_queued_chunk_delivers_the_chunk_first() {
    let (writer, body) = RequestBody::new();
    support::block_on(writer.write(b"queued".to_vec())).unwrap();
    writer.finish();
    let error = support::block_on(writer.write(b"late".to_vec())).unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);
    writer.abandon();
    assert_eq!(support::block_on(body.bytes()).unwrap(), b"queued");
}

#[test]
fn an_abandon_behind_a_queued_chunk_fails_the_body_after_the_chunk() {
    let (writer, mut body) = RequestBody::new();
    support::block_on(writer.write(b"queued".to_vec())).unwrap();
    writer.abandon();
    writer.finish();
    let first = support::block_on(body.next_chunk()).unwrap().unwrap();
    assert_eq!(first, b"queued");
    let failed = support::block_on(body.next_chunk()).unwrap().unwrap_err();
    assert_eq!(failed.code(), ErrorCode::NetworkError);
    assert!(support::block_on(body.next_chunk()).is_none());
}

#[test]
fn a_write_after_the_fetch_failed_reports_the_fetch_failure() {
    let (writer, body) = RequestBody::new();
    writer
        .fetch_failure()
        .set(&Error::new(ErrorCode::Timeout, "the fetch timed out"));
    drop(body);
    let error = support::block_on(writer.write(b"more".to_vec())).unwrap_err();
    assert_eq!(error.code(), ErrorCode::Timeout);
}
