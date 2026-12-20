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
        let body = response_body(case["frames"].as_array().unwrap());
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
        let operation = Operation::<bool, Error>::start(
            move |future| *holder.lock().unwrap() = Some(future),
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
                    support::block_on(operation.finished()).unwrap();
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
