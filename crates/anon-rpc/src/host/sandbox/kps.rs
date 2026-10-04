//! The guest's KPS capability (§10): connections, their streams and
//! datagrams.

use std::{future::Future, pin::Pin, sync::Arc};

use bytes::Bytes;
use serde_json::{Value as Json, json};

use super::{Host, Keep, KpsStream, Reply, id_of, text, unknown, unsupported};
use crate::{
    Error, ErrorCode,
    kps::{self, CloseInfo, KpsAddr, Reason},
};

impl Host {
    /// The guest's requests on KPS connections and streams.
    pub(super) fn kps(&self, id: u64, method: &str, args: &Json, bytes: Option<Bytes>) {
        let seq = args.get("seq").and_then(Json::as_u64);
        let reason = || reason_of(args.get("reason").unwrap_or(&Json::Null));
        let connection = || {
            self.state
                .borrow()
                .connections
                .get(&id_of(args, "conn"))
                .cloned()
        };
        let stream = || {
            self.state
                .borrow()
                .streams
                .get(&id_of(args, "stream"))
                .cloned()
        };
        let next = || {
            let mut state = self.state.borrow_mut();
            state.next_id += 1;
            state.next_id
        };
        match method {
            "kps.dial" | "kps.openStream" => {
                let addr = match KpsAddr::parse(&text(args, "addr")) {
                    Ok(addr) => addr,
                    Err(error) => return self.settle_soon(id, Err(error)),
                };
                let handle = next();
                let sugar = method == "kps.openStream";
                self.spawn_abortable(id, seq, async move {
                    let connection = Arc::new(kps::dial(&addr).await?);
                    if sugar {
                        let stream = connection.open_stream().await?;
                        let entry = KpsStream {
                            stream,
                            owned: Some(connection),
                        };
                        return Ok(Reply {
                            value: Some(json!({"stream": handle})),
                            bytes: None,
                            keep: Some(Keep::Stream(handle, Arc::new(entry))),
                        });
                    }
                    let remote = connection.remote_address();
                    Ok(Reply {
                        value: Some(json!({
                            "conn": handle,
                            "remoteAddress": {"ip": remote.ip().to_string(), "port": remote.port()},
                        })),
                        bytes: None,
                        keep: Some(Keep::Connection(handle, connection)),
                    })
                });
            }
            "kps.open" | "kps.accept" => {
                let Some(connection) = connection() else {
                    return self.settle_soon(id, Err(unknown("KPS connection")));
                };
                let handle = next();
                let accept = method == "kps.accept";
                self.spawn_abortable(id, seq, async move {
                    let stream = if accept {
                        connection.accept_stream().await?
                    } else {
                        connection.open_stream().await?
                    };
                    let entry = KpsStream {
                        stream,
                        owned: None,
                    };
                    Ok(Reply {
                        value: Some(json!({"stream": handle})),
                        bytes: None,
                        keep: Some(Keep::Stream(handle, Arc::new(entry))),
                    })
                });
            }
            "kps.send" => {
                let sent = match connection() {
                    Some(connection) => connection
                        .send_datagram(bytes.unwrap_or_default())
                        .map(|()| Reply::default()),
                    None => Err(unknown("KPS connection")),
                };
                self.settle_soon(id, sent);
            }
            "kps.receive" => match connection() {
                Some(connection) => self.spawn_abortable(id, seq, async move {
                    Ok(Reply::bytes(connection.receive_datagram().await?))
                }),
                None => self.settle_soon(id, Err(unknown("KPS connection"))),
            },
            "kps.close" => {
                let connection = self
                    .state
                    .borrow_mut()
                    .connections
                    .remove(&id_of(args, "conn"));
                if let Some(connection) = connection {
                    connection.close(reason());
                }
                self.settle_soon(id, Ok(Reply::default()));
            }
            "kps.closed" => match connection() {
                Some(connection) => drop(self.spawn(id, async move {
                    Ok(Reply::value(close_info(connection.closed().await)))
                })),
                None => self.settle_soon(id, Err(unknown("KPS connection"))),
            },
            _ => {
                let Some(entry) = stream() else {
                    return self.settle_soon(id, Err(unknown("KPS stream")));
                };
                let reason = reason();
                let operation: Pin<Box<dyn Future<Output = Result<Reply, Error>> + Send>> =
                    match method {
                        "kps.read" => Box::pin(async move {
                            Ok(match entry.stream.read().await? {
                                Some(bytes) => Reply::bytes(bytes),
                                None => Reply::done(),
                            })
                        }),
                        "kps.write" => Box::pin(async move {
                            entry.stream.write(bytes.unwrap_or_default()).await?;
                            Ok(Reply::default())
                        }),
                        "kps.closeWrite" => Box::pin(async move {
                            entry.stream.close_write().await?;
                            Ok(Reply::default())
                        }),
                        "kps.cancelRead" => Box::pin(async move {
                            entry.stream.cancel_read(reason).await;
                            Ok(Reply::default())
                        }),
                        "kps.resetWrite" => Box::pin(async move {
                            entry.stream.reset_write(reason).await;
                            Ok(Reply::default())
                        }),
                        "kps.closeStream" => {
                            self.state
                                .borrow_mut()
                                .streams
                                .remove(&id_of(args, "stream"));
                            Box::pin(async move {
                                entry.stream.close(reason).await;
                                if let Some(connection) = &entry.owned {
                                    connection.close(Reason::default());
                                }
                                Ok(Reply::default())
                            })
                        }
                        "kps.streamClosed" => Box::pin(async move {
                            Ok(Reply::value(close_info(entry.stream.closed().await)))
                        }),
                        _ => return self.settle_soon(id, Err(unsupported(method))),
                    };
                self.spawn(id, operation);
            }
        }
    }
}

fn reason_of(value: &Json) -> Reason {
    Reason {
        code: value
            .get("code")
            .and_then(Json::as_str)
            .and_then(ErrorCode::parse),
        message: value
            .get("message")
            .and_then(Json::as_str)
            .map(str::to_owned),
    }
}

fn close_info(info: CloseInfo) -> Json {
    let mut out = json!({"ok": info.ok});
    if let Some(reason) = info.reason {
        out["reason"] = json!({
            "code": reason.code.map(ErrorCode::as_str),
            "message": reason.message,
        });
    }
    out
}
