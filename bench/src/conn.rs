//! One browser's debugging connection. CDP and WebDriver BiDi both send JSON
//! with an `id` for a reply and no `id` for an event, so one reader thread
//! serves both, and any number of sample threads can call at once.

use crate::ws;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{Sender, channel};
use std::sync::{Arc, Mutex};
use std::time::Duration;

type Waiter = Sender<Result<Value, String>>;
type OnEvent = Box<dyn Fn(&Conn, Value) + Send + Sync>;

pub struct Conn {
    writer: Mutex<ws::Writer>,
    next: AtomicU64,
    pending: Mutex<HashMap<u64, Waiter>>,
    closed: AtomicBool,
    on_event: OnEvent,
}

impl Conn {
    pub fn connect(url: &str, on_event: OnEvent) -> io::Result<Arc<Self>> {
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
            while let Ok(message) = reader.next() {
                match message {
                    ws::Message::Text(text) => serving.dispatch(&text),
                    ws::Message::Ping(payload) => {
                        let _ = serving.writer.lock().unwrap().pong(&payload);
                    }
                    ws::Message::Close => break,
                }
            }
            serving.closed.store(true, Ordering::SeqCst);
            for (_, waiter) in serving.pending.lock().unwrap().drain() {
                let _ = waiter.send(Err("the browser closed the connection".into()));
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
                if let Some(waiter) = self.pending.lock().unwrap().remove(&id) {
                    let _ = waiter.send(reply(value));
                }
            }
            None => (self.on_event)(self, value),
        }
    }

    /// Sends a command and waits for its reply. `session` is CDP's flat-mode
    /// session; BiDi passes none.
    pub fn call(
        &self,
        method: &str,
        params: Value,
        session: Option<&str>,
        timeout: Duration,
    ) -> Result<Value, String> {
        if self.closed.load(Ordering::SeqCst) {
            return Err("the browser closed the connection".into());
        }
        let id = self.next.fetch_add(1, Ordering::Relaxed);
        let (tx, rx) = channel();
        self.pending.lock().unwrap().insert(id, tx);
        self.send(id, method, params, session)?;
        match rx.recv_timeout(timeout) {
            Ok(result) => result,
            Err(_) => {
                self.pending.lock().unwrap().remove(&id);
                Err(format!("{method}: no reply in {} s", timeout.as_secs()))
            }
        }
    }

    /// Sends a command without waiting. The reader thread uses this, since it
    /// is the thread a reply would arrive on.
    pub fn post(&self, method: &str, params: Value, session: Option<&str>) {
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
        let mut message = json!({ "id": id, "method": method, "params": params });
        if let Some(session) = session {
            message["sessionId"] = json!(session);
        }
        self.writer
            .lock()
            .unwrap()
            .text(&message.to_string())
            .map_err(|e| format!("{method}: {e}"))
    }
}

/// A reply's result or error, in CDP's shape (`error.message`) or BiDi's
/// (`type: "error"`, `error`, `message`).
fn reply(value: Value) -> Result<Value, String> {
    if value.get("type").and_then(Value::as_str) == Some("error") {
        return Err(format!(
            "{}: {}",
            value["error"].as_str().unwrap_or("error"),
            value["message"].as_str().unwrap_or("")
        ));
    }
    if let Some(error) = value.get("error") {
        return Err(error["message"]
            .as_str()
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
        assert_eq!(reply(cdp_ok).unwrap(), json!({"a":1}));
        let cdp_err = json!({"id":1,"error":{"code":-32000,"message":"No target"}});
        assert_eq!(reply(cdp_err).unwrap_err(), "No target");
        let bidi_ok = json!({"type":"success","id":1,"result":{"b":2}});
        assert_eq!(reply(bidi_ok).unwrap(), json!({"b":2}));
        let bidi_err = json!({"type":"error","id":1,"error":"unknown command","message":"nope"});
        assert_eq!(reply(bidi_err).unwrap_err(), "unknown command: nope");
    }
}
