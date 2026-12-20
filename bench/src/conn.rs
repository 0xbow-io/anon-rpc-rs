use crate::ws;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io;
use std::sync::mpsc::{Receiver, RecvTimeoutError, SyncSender, sync_channel};
use std::time::Duration;

const CLOSED: &str = "the browser closed the connection";
const CONN_MAILBOX_CAPACITY: usize = 256;
const REPLY_MAILBOX_CAPACITY: usize = 2;
type OnEvent = Box<dyn Fn(&Conn, Value) + Send>;

enum Command {
    Call {
        method: String,
        params: Value,
        session: Option<String>,
        reply: Option<SyncSender<Reply>>,
    },
    Cancel(u64),
    Answer {
        id: u64,
        result: Result<Value, String>,
    },
    Pong(Vec<u8>),
    Closed,
}

enum Reply {
    Sent(Result<u64, String>),
    Done(Result<Value, String>),
}

#[derive(Clone)]
pub(crate) struct Conn {
    mailbox: SyncSender<Command>,
}

struct Owner {
    writer: ws::Writer,
    next_id: u64,
    pending: HashMap<u64, SyncSender<Reply>>,
    closed: bool,
}

impl Conn {
    pub(crate) fn connect(url: &str, on_event: OnEvent) -> io::Result<Self> {
        let (mut reader, writer) = ws::connect(url)?;
        let (mailbox, inbox) = sync_channel(CONN_MAILBOX_CAPACITY);
        let owner = Owner {
            writer,
            next_id: 1,
            pending: HashMap::new(),
            closed: false,
        };
        std::thread::spawn(move || owner.serve(inbox));
        let conn = Self { mailbox };
        let serving = conn.clone();
        std::thread::spawn(move || {
            // Bound: ends when the browser closes the socket: a Close frame, EOF or a read error.
            while let Ok(message) = reader.next() {
                match message {
                    ws::Message::Text(text) => serving.dispatch(&text, &on_event),
                    ws::Message::Ping(payload) => serving.tell(Command::Pong(payload)),
                    ws::Message::Close => break,
                }
            }
            serving.tell(Command::Closed);
        });
        Ok(conn)
    }

    fn tell(&self, command: Command) {
        let _ = self.mailbox.send(command);
    }

    fn dispatch(&self, text: &str, on_event: &OnEvent) {
        let Ok(value) = serde_json::from_str::<Value>(text) else {
            return;
        };
        match value.get("id").and_then(Value::as_u64) {
            Some(id) => self.tell(Command::Answer {
                id,
                result: reply(&value),
            }),
            None => on_event(self, value),
        }
    }

    pub(crate) fn call(
        &self,
        method: &str,
        params: Value,
        session: Option<&str>,
        timeout: Duration,
    ) -> Result<Value, String> {
        let (reply, replies) = sync_channel(REPLY_MAILBOX_CAPACITY);
        let call = Command::Call {
            method: method.to_owned(),
            params,
            session: session.map(str::to_owned),
            reply: Some(reply),
        };
        self.mailbox.send(call).map_err(|_| CLOSED.to_owned())?;
        let id = match replies.recv() {
            Ok(Reply::Sent(sent)) => sent?,
            Ok(Reply::Done(_)) | Err(_) => return Err(CLOSED.into()),
        };
        match replies.recv_timeout(timeout) {
            Ok(Reply::Done(result)) => result,
            Ok(Reply::Sent(_)) | Err(RecvTimeoutError::Disconnected) => Err(CLOSED.into()),
            Err(RecvTimeoutError::Timeout) => {
                self.tell(Command::Cancel(id));
                Err(format!("{method}: no reply in {} s", timeout.as_secs()))
            }
        }
    }

    pub(crate) fn post(&self, method: &str, params: Value, session: Option<&str>) {
        self.tell(Command::Call {
            method: method.to_owned(),
            params,
            session: session.map(str::to_owned),
            reply: None,
        });
    }
}

impl Owner {
    fn serve(mut self, inbox: Receiver<Command>) {
        for command in inbox {
            match command {
                Command::Call {
                    method,
                    params,
                    session,
                    reply,
                } => self.call(&method, params, session.as_deref(), reply),
                Command::Cancel(id) => {
                    self.pending.remove(&id);
                }
                Command::Answer { id, result } => {
                    if let Some(waiter) = self.pending.remove(&id) {
                        let _ = waiter.send(Reply::Done(result));
                    }
                }
                Command::Pong(payload) => {
                    let _ = self.writer.pong(&payload);
                }
                Command::Closed => {
                    self.closed = true;
                    for (_, waiter) in self.pending.drain() {
                        let _ = waiter.send(Reply::Done(Err(CLOSED.into())));
                    }
                }
            }
        }
    }

    fn call(
        &mut self,
        method: &str,
        params: Value,
        session: Option<&str>,
        reply: Option<SyncSender<Reply>>,
    ) {
        let sent = if self.closed {
            Err(CLOSED.to_owned())
        } else {
            let id = self.next_id;
            self.next_id += 1;
            let text = message(id, method, params, session);
            self.writer
                .text(&text)
                .map(|()| id)
                .map_err(|e| format!("{method}: {e}"))
        };
        let Some(reply) = reply else {
            return;
        };
        if let Ok(id) = sent {
            self.pending.insert(id, reply.clone());
        }
        let _ = reply.send(Reply::Sent(sent));
    }
}

fn message(id: u64, method: &str, params: Value, session: Option<&str>) -> String {
    let mut message = serde_json::Map::new();
    message.insert("id".to_owned(), json!(id));
    message.insert("method".to_owned(), json!(method));
    message.insert("params".to_owned(), params);
    if let Some(session) = session {
        message.insert("sessionId".to_owned(), json!(session));
    }
    Value::Object(message).to_string()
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
    use serde_json::Value;

    use super::reply;

    #[test]
    fn reads_both_protocols_replies() {
        let vectors: Value = serde_json::from_str(include_str!("../vectors/conn.json")).unwrap();
        let cases = vectors["reply"].as_array().unwrap();
        assert!(!cases.is_empty(), "conn.json has no reply cases");
        for case in cases {
            let got = reply(&case["message"]);
            let result = case.get("result").ok_or_else(|| case["error"].as_str());
            let got = got.as_ref().map_err(|error| Some(error.as_str()));
            assert_eq!(got, result, "{}", case["name"]);
        }
    }
}
