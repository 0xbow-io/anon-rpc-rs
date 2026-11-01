//! The host's calls into the guest (§8, §9): queued until the guest
//! accepts one, then answered with a response head and a body.

use std::sync::Arc;

use bytes::Bytes;
use http::{HeaderName, HeaderValue, Response, StatusCode, Uri};
use serde_json::{Value as Json, json};

use super::{
    Call, Host, InFlight, Message, Reply, aborted, header_list, id_of, read_body, unknown,
    unsupported,
};
use crate::{
    Body, Error, ErrorCode, Redirect, ResponseUrl, Value,
    host::{hex, pipe, to_hex},
};

impl Host {
    /// Hand `call` to the first waiting `acceptCall`, or queue it.
    pub(super) fn offer(&self, call: Call) {
        if call.respond.is_closed() {
            return;
        }
        let accept = self.state.borrow_mut().accepts.pop_front();
        match accept {
            Some((promise, _)) => self.deliver(promise, call),
            None => self.state.borrow_mut().calls.push_back(call),
        }
    }

    fn deliver(&self, promise: u64, call: Call) {
        let mut init = json!({
            "method": call.method,
            "headers": call.headers.iter().map(|(k, v)| json!([k, v])).collect::<Vec<_>>(),
        });
        if let Some(redirect) = call.redirect {
            init["redirect"] = json!(match redirect {
                Redirect::Follow => "follow",
                Redirect::Manual => "manual",
                Redirect::Error => "error",
            });
        }
        // §9.1 forwarded entries, apart from the modeled members so that none
        // can take one's place; the guest spreads them into requestInit.
        if !call.fields.is_empty() {
            init["forwarded"] = plain_json(&Value::Map(call.fields));
        }
        let mut value =
            json!({"id": call.id, "kind": "fetch", "url": call.url, "requestInit": init});
        let (bytes, request_body) = match call.body.map(Body::into_full) {
            None => (None, None),
            Some(Ok(bytes)) => (Some(bytes), None),
            Some(Err(body)) => {
                value["body"] = json!("stream");
                (None, Some(Arc::new(tokio::sync::Mutex::new(body))))
            }
        };
        self.state.borrow_mut().in_flight.insert(
            call.id,
            InFlight {
                url: call.url,
                respond: Some(call.respond),
                request_body,
                writer: None,
            },
        );
        self.settle_soon(
            promise,
            Ok(Reply {
                value: Some(value),
                bytes,
                keep: None,
            }),
        );
    }

    /// The guest's requests to accept a call and to stream its bodies.
    pub(super) fn call(&self, id: u64, method: &str, args: &Json, bytes: Option<Bytes>) {
        match method {
            "call.accept" => {
                let seq = args.get("seq").and_then(Json::as_u64);
                let call = {
                    let mut state = self.state.borrow_mut();
                    loop {
                        match state.calls.pop_front() {
                            Some(call) if call.respond.is_closed() => {}
                            next => break next,
                        }
                    }
                };
                match call {
                    Some(call) => self.deliver(id, call),
                    None => self.state.borrow_mut().accepts.push_back((id, seq)),
                }
            }
            "call.read" => {
                let body = self
                    .state
                    .borrow()
                    .in_flight
                    .get(&id_of(args, "id"))
                    .and_then(|call| call.request_body.clone());
                match body {
                    Some(body) => drop(self.spawn(id, read_body(body))),
                    None => self.settle_soon(id, Ok(Reply::done())),
                }
            }
            "call.write" => {
                let call = id_of(args, "id");
                let writer = self
                    .state
                    .borrow()
                    .in_flight
                    .get(&call)
                    .and_then(|entry| entry.writer.clone());
                let Some(writer) = writer else {
                    return self.settle_soon(id, Err(unknown("call body")));
                };
                let sender = self.sender.clone();
                self.spawn(id, async move {
                    let written = writer.write(bytes.unwrap_or_default()).await;
                    if written.is_err() {
                        let _ = sender.send(Message::CallDropped(call));
                    }
                    written.map(|()| Reply::default())
                });
            }
            _ => self.settle_soon(id, Err(unsupported(method))),
        }
    }

    /// The guest's events that abort an accept and answer or fail a call.
    pub(super) fn call_event(&self, method: &str, args: &Json, bytes: Option<Bytes>) {
        match method {
            "call.accept.abort" => {
                let seq = args.get("seq").and_then(Json::as_u64);
                let mut state = self.state.borrow_mut();
                if let Some(index) = state.accepts.iter().position(|(_, s)| *s == seq) {
                    let (promise, _) = state.accepts.remove(index).expect("found above");
                    drop(state);
                    self.settle_soon(promise, Err(aborted()));
                }
            }
            "call.respond" => self.respond(args, bytes),
            "call.end" => {
                let call = self.state.borrow_mut().in_flight.remove(&id_of(args, "id"));
                if let Some(writer) = call.and_then(|call| call.writer) {
                    writer.finish();
                }
            }
            "call.fail" => {
                let Some(call) = self.state.borrow_mut().in_flight.remove(&id_of(args, "id"))
                else {
                    return;
                };
                let error = &args["error"];
                let details = match error.get("details").and_then(plain_value) {
                    Some(Value::Map(details)) => details,
                    _ => Vec::new(),
                };
                let error = Error::worker(
                    error.get("code").and_then(Json::as_str),
                    error
                        .get("message")
                        .and_then(Json::as_str)
                        .unwrap_or("the worker failed the call"),
                )
                .with_details(details);
                if let Some(respond) = call.respond {
                    let _ = respond.send(Err(error));
                } else if let Some(writer) = call.writer {
                    writer.fail(error);
                }
            }
            _ => {}
        }
    }

    /// Answer a call's fetch with the head the guest responded with.
    fn respond(&self, args: &Json, bytes: Option<Bytes>) {
        let call = id_of(args, "id");
        let mut state = self.state.borrow_mut();
        let Some(entry) = state.in_flight.get_mut(&call) else {
            return;
        };
        let Some(respond) = entry.respond.take() else {
            return;
        };
        let head = response_head(args, &entry.url);
        let streams = args.get("body").and_then(Json::as_str) == Some("stream");
        let response = head.map(|mut response| {
            if streams {
                let (writer, body, gone) = pipe::pipe(self.shared.termination());
                entry.writer = Some(writer);
                *response.body_mut() = body;
                // A dropped response body aborts the call.
                let sender = self.sender.clone();
                self.runtime.spawn(async move {
                    let _ = gone.await;
                    let _ = sender.send(Message::CallDropped(call));
                });
            } else {
                *response.body_mut() = Body::from(bytes.unwrap_or_default());
            }
            // §9.2: no body, as the Fetch standard's `Response` has none for
            // these. A dropped stream aborts the call, as the browser cancels it.
            if matches!(response.status().as_u16(), 204 | 205 | 304) {
                *response.body_mut() = Body::empty();
            }
            response
        });
        if !streams || response.is_err() {
            state.in_flight.remove(&call);
        }
        drop(state);
        let _ = respond.send(response);
    }
}

/// The response head a guest answered a call with.
fn response_head(args: &Json, request_url: &str) -> Result<Response<Body>, Error> {
    let invalid = |what: &str| {
        Error::new(
            ErrorCode::ProtocolError,
            format!("the worker responded with an invalid {what}"),
        )
    };
    // A status the Fetch standard's `Response` refuses, as a browser does;
    // none is 200.
    let status = args.get("status").map_or(Some(200), Json::as_u64);
    let status = status
        .and_then(|status| u16::try_from(status).ok())
        .filter(|status| (200..=599).contains(status))
        .and_then(|status| StatusCode::from_u16(status).ok())
        .ok_or_else(|| invalid("status"))?;
    let mut response = Response::new(Body::empty());
    *response.status_mut() = status;
    for (name, value) in header_list(&args["headers"]) {
        let name = HeaderName::try_from(name).map_err(|_| invalid("header"))?;
        let value = HeaderValue::try_from(value).map_err(|_| invalid("header"))?;
        response.headers_mut().append(name, value);
    }
    // The worker's final URL, or the request's when it gives none or one that
    // does not parse: every response carries one.
    let url = args
        .get("url")
        .and_then(Json::as_str)
        .and_then(|url| url.parse::<Uri>().ok())
        .or_else(|| request_url.parse().ok());
    if let Some(url) = url {
        response.extensions_mut().insert(ResponseUrl(url));
    }
    Ok(response)
}

/// A plain value (§9.4) in the JSON encoding of harness-core's
/// `encodePlain`, which the guest's `decodePlain` reads. Every array is
/// tagged, and the tag says what it stands for. Anything untagged is a JSON
/// primitive that means itself. Object keys travel as array elements, so a
/// `__proto__` key never reaches a prototype.
pub(super) fn plain_json(value: &Value) -> Json {
    match value {
        Value::Undefined => json!(["u"]),
        Value::Null => Json::Null,
        Value::Bool(b) => json!(b),
        Value::Number(n) if n.is_nan() => json!(["n", "NaN"]),
        Value::Number(n) if *n == 0.0 && n.is_sign_negative() => json!(["n", "-0"]),
        Value::Number(n) if n.is_infinite() => {
            json!(["n", if *n > 0.0 { "Infinity" } else { "-Infinity" }])
        }
        Value::Number(n) => json!(n),
        Value::String(s) => json!(s),
        Value::Bytes(bytes) => json!(["b", to_hex(bytes)]),
        Value::ArrayBuffer(bytes) => json!(["ab", to_hex(bytes)]),
        Value::Array(items) => Json::Array(
            std::iter::once(json!("a"))
                .chain(items.iter().map(plain_json))
                .collect(),
        ),
        Value::Map(entries) => Json::Array(
            std::iter::once(json!("o"))
                .chain(
                    entries
                        .iter()
                        .flat_map(|(key, item)| [json!(key), plain_json(item)]),
                )
                .collect(),
        ),
    }
}

/// The plain value the guest's `encodePlain` encoded, as `plain_json` writes
/// it, or `None` when it is malformed.
fn plain_value(json: &Json) -> Option<Value> {
    let Json::Array(tagged) = json else {
        return Some(match json {
            Json::Null => Value::Null,
            Json::Bool(b) => Value::Bool(*b),
            Json::Number(n) => Value::Number(n.as_f64()?),
            Json::String(s) => Value::String(s.clone()),
            _ => return None,
        });
    };
    let (tag, rest) = tagged.split_first()?;
    let text = |i: usize| rest.get(i).and_then(Json::as_str);
    Some(match tag.as_str()? {
        "u" => Value::Undefined,
        "n" => Value::Number(match text(0)? {
            "-0" => -0.0,
            other => other.parse().ok()?,
        }),
        "b" => Value::Bytes(hex(text(0)?)?),
        "ab" => Value::ArrayBuffer(hex(text(0)?)?),
        "a" => Value::Array(rest.iter().map(plain_value).collect::<Option<_>>()?),
        "o" => Value::Map(
            rest.chunks(2)
                .map(|pair| {
                    Some((
                        pair.first()?.as_str()?.to_owned(),
                        plain_value(pair.get(1)?)?,
                    ))
                })
                .collect::<Option<_>>()?,
        ),
        _ => return None,
    })
}
