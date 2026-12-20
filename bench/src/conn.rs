use crate::ws;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{Sender, channel};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;

type Waiter = Sender<Result<Value, String>>;

const CLOSED: &str = "the browser closed the connection";
type OnEvent = Box<dyn Fn(&Conn, Value) + Send + Sync>;

pub(crate) struct Conn {
    writer: Mutex<ws::Writer>,
    next: AtomicU64,
    pending: Mutex<HashMap<u64, Waiter>>,
    closed: AtomicBool,
    on_event: OnEvent,
}

impl Conn {
    pub(crate) fn connect(url: &str, on_event: OnEvent) -> io::Result<Arc<Self>> {
        let (mut reader, writer) = ws::connect(url)?;
        let conn = Arc::new(Self {
            writer: Mutex::new(writer),
            next: AtomicU64::new(1),
            pending: Mutex::new(HashMap::new()),
            closed: AtomicBool::new(false),
            on_event,
        });
        let serving = conn.clone();
        std::thread::spawn(move || {
            // Bound: ends when the browser closes the socket: a Close frame, EOF or a read error.
            while let Ok(message) = reader.next() {
                match message {
                    ws::Message::Text(text) => serving.dispatch(&text),
                    ws::Message::Ping(payload) => {
                        let _ = serving
                            .writer
                            .lock()
                            .unwrap_or_else(PoisonError::into_inner)
                            .pong(&payload);
                    }
                    ws::Message::Close => break,
                }
            }
            serving.closed.store(true, Ordering::SeqCst);
            let waiters = std::mem::take(
                &mut *serving
                    .pending
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner),
            );
            for waiter in waiters.into_values() {
                let _ = waiter.send(Err(CLOSED.into()));
            }
        });
        Ok(conn)
    }

    fn dispatch(&self, text: &str) {
        let Ok(value) = serde_json::from_str::<Value>(text) else {
            return;
        };
        match value.get("id").and_then(Value::as_u64) {
            Some(id) => {
                let waiter = self
                    .pending
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .remove(&id);
                if let Some(waiter) = waiter {
                    let _ = waiter.send(reply(&value));
                }
            }
            None => (self.on_event)(self, value),
        }
    }

    pub(crate) fn call(
        &self,
        method: &str,
        params: Value,
        session: Option<&str>,
        timeout: Duration,
    ) -> Result<Value, String> {
        if self.closed.load(Ordering::SeqCst) {
            return Err(CLOSED.into());
        }
        let id = self.next.fetch_add(1, Ordering::Relaxed);
        let (tx, rx) = channel();
        self.pending
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(id, tx);
        self.send(id, method, params, session)?;
        if let Ok(result) = rx.recv_timeout(timeout) {
            return result;
        }
        self.pending
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .remove(&id);
        Err(format!("{method}: no reply in {} s", timeout.as_secs()))
    }

    pub(crate) fn post(&self, method: &str, params: Value, session: Option<&str>) {
        let id = self.next.fetch_add(1, Ordering::Relaxed);
        let _ = self.send(id, method, params, session);
    }

    fn send(
        &self,
        id: u64,
        method: &str,
        params: Value,
        session: Option<&str>,
    ) -> Result<(), String> {
        let mut message = serde_json::Map::new();
        message.insert("id".to_owned(), json!(id));
        message.insert("method".to_owned(), json!(method));
        message.insert("params".to_owned(), params);
        if let Some(session) = session {
            message.insert("sessionId".to_owned(), json!(session));
        }
        self.writer
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .text(&Value::Object(message).to_string())
            .map_err(|e| format!("{method}: {e}"))
    }
}

fn reply(value: &Value) -> Result<Value, String> {
    if value.get("type").and_then(Value::as_str) == Some("error") {
        return Err(format!(
            "{}: {}",
            value
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("error"),
            value.get("message").and_then(Value::as_str).unwrap_or("")
        ));
    }
    if let Some(error) = value.get("error") {
        return Err(error
            .get("message")
            .and_then(Value::as_str)
            .map_or_else(|| error.to_string(), str::to_owned));
    }
    Ok(value.get("result").cloned().unwrap_or(Value::Null))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_both_protocols_replies() {
        let cdp_ok = json!({"id":1,"result":{"a":1}});
        assert_eq!(reply(&cdp_ok).unwrap(), json!({"a":1}));
        let cdp_err = json!({"id":1,"error":{"code":-32000,"message":"No target"}});
        assert_eq!(reply(&cdp_err).unwrap_err(), "No target");
        let bidi_ok = json!({"type":"success","id":1,"result":{"b":2}});
        assert_eq!(reply(&bidi_ok).unwrap(), json!({"b":2}));
        let bidi_err = json!({"type":"error","id":1,"error":"unknown command","message":"nope"});
        assert_eq!(reply(&bidi_err).unwrap_err(), "unknown command: nope");
    }
}
