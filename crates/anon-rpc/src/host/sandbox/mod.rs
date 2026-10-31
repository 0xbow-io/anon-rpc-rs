//! The QuickJS sandbox a worker bundle runs in, on a dedicated thread, and
//! the bridge that serves its capability API (§7 to §13).
//!
//! The guest's platform is the prelude, the parts under `prelude/`. It
//! reaches the host through four functions, which it captures and deletes
//! from the global object: `__host_send(method, json, bytes)` for events,
//! `__host_request(method, json, bytes)` for requests answered with a
//! promise of `[json, bytes]`, and the synchronous `__host_random` and
//! `__host_url`. Every capability is a request or an event; the guest has no
//! other filesystem, network or host object.

mod bridge;
mod calls;
mod fetch;
mod kps;
mod log;
mod thread;

use std::{
    cell::RefCell,
    collections::{HashMap, VecDeque},
    future::Future,
    sync::Arc,
    time::Duration,
};

use bytes::Bytes;
use http::Response;
use http_body_util::BodyExt as _;
use rquickjs::{Array, ArrayBuffer, Ctx, Exception, Function, Persistent};
use serde_json::{Value as Json, json};
use tokio::{
    runtime::Handle,
    sync::{mpsc, oneshot},
    task::AbortHandle,
};
use tokio_util::sync::CancellationToken;

pub(crate) use self::thread::start;
use super::{pipe::Writer, storage::Storage};
use crate::{
    AnonRpcWorker, Body, Error, ErrorCode, Redirect, Value,
    kps::{Connection, Stream},
    worker::Shared,
};

/// What the host sends the guest thread.
pub(crate) enum Message {
    /// A host fetch, for the guest to accept.
    Call(Call),
    /// The host dropped a call's fetch or response body.
    CallDropped(u64),
    /// The outcome of a guest request.
    Settle(u64, Result<Reply, Error>),
    /// The worker ended.
    Shutdown,
}

/// A host fetch waiting for the guest.
pub(crate) struct Call {
    pub(crate) id: u64,
    pub(crate) url: String,
    pub(crate) method: String,
    pub(crate) headers: Vec<(String, String)>,
    pub(crate) redirect: Option<Redirect>,
    /// Forwarded entries (§9.1), delivered beside the members §9.1 models.
    pub(crate) fields: Vec<(String, Value)>,
    pub(crate) body: Option<Body>,
    pub(crate) respond: oneshot::Sender<Result<Response<Body>, Error>>,
}

/// The answer to a guest request: its JSON, its bytes, and a resource for
/// the guest thread to keep.
#[derive(Default)]
pub(crate) struct Reply {
    value: Option<Json>,
    bytes: Option<Bytes>,
    keep: Option<Keep>,
}

impl Reply {
    fn value(value: Json) -> Self {
        Self {
            value: Some(value),
            ..Self::default()
        }
    }

    fn bytes(bytes: Bytes) -> Self {
        Self {
            bytes: Some(bytes),
            ..Self::default()
        }
    }

    fn done() -> Self {
        Self::value(json!({"done": true}))
    }
}

/// A resource a request created, stored under the id the guest knows it by.
enum Keep {
    FetchBody(u64, Body),
    Connection(u64, Arc<Connection>),
    Stream(u64, Arc<KpsStream>),
}

/// A KPS stream, and the connection `kps.openStream` dialed for it alone.
struct KpsStream {
    stream: Stream,
    owned: Option<Arc<Connection>>,
}

/// A call the guest accepted and has not finished answering.
struct InFlight {
    url: String,
    respond: Option<oneshot::Sender<Result<Response<Body>, Error>>>,
    request_body: Option<Arc<tokio::sync::Mutex<Body>>>,
    writer: Option<Writer>,
}

/// A guest fetch in progress.
#[derive(Default)]
struct GuestFetch {
    cancel: CancellationToken,
    upload: Option<Writer>,
    body: Option<Arc<tokio::sync::Mutex<Body>>>,
}

/// The guest thread's state. Only the guest thread touches it, and never
/// while guest code runs, so no borrow is held across a call into the guest.
#[derive(Default)]
struct State {
    pending: HashMap<u64, (Persistent<Function<'static>>, Persistent<Function<'static>>)>,
    next_id: u64,
    calls: VecDeque<Call>,
    accepts: VecDeque<(u64, Option<u64>)>,
    in_flight: HashMap<u64, InFlight>,
    fetches: HashMap<u64, GuestFetch>,
    timers: HashMap<u64, (u64, AbortHandle)>,
    connections: HashMap<u64, Arc<Connection>>,
    streams: HashMap<u64, Arc<KpsStream>>,
    /// The token of each abortable request in flight, by the guest's `seq`,
    /// with the request's id.
    aborts: HashMap<u64, (u64, CancellationToken)>,
    on_call_abort: Option<Persistent<Function<'static>>>,
}

/// The host's half of the bridge.
struct Host {
    state: RefCell<State>,
    /// Requests settled during a host function, delivered once it returns.
    ready: RefCell<VecDeque<(u64, Result<Reply, Error>)>>,
    shared: Arc<Shared>,
    runtime: Handle,
    sender: mpsc::UnboundedSender<Message>,
    network: AnonRpcWorker,
    storage: Arc<Storage>,
}

fn aborted() -> Error {
    Error::new(ErrorCode::Cancelled, "The operation was aborted.")
}

fn unknown(what: &str) -> Error {
    Error::new(ErrorCode::Closed, format!("no such {what}"))
}

fn unsupported(method: &str) -> Error {
    Error::new(
        ErrorCode::Unsupported,
        format!("no such capability: {method}"),
    )
}

fn id_of(args: &Json, key: &str) -> u64 {
    args.get(key).and_then(Json::as_u64).unwrap_or(0)
}

fn text(args: &Json, key: &str) -> String {
    args.get(key)
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

fn header_list(headers: &Json) -> Vec<(String, String)> {
    headers
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|pair| {
            Some((
                pair.get(0)?.as_str()?.to_owned(),
                pair.get(1)?.as_str()?.to_owned(),
            ))
        })
        .collect()
}

/// Read the next data from `body`: its bytes, or `done` at its end.
async fn read_body(body: Arc<tokio::sync::Mutex<Body>>) -> Result<Reply, Error> {
    let mut body = body.lock().await;
    loop {
        match body.frame().await {
            None => return Ok(Reply::done()),
            Some(frame) => {
                if let Ok(data) = frame?.into_data() {
                    return Ok(Reply::bytes(data));
                }
            }
        }
    }
}

impl Host {
    /// Settle request `id` once the current entry into the guest returns.
    fn settle_soon(&self, id: u64, result: Result<Reply, Error>) {
        self.ready.borrow_mut().push_back((id, result));
    }

    /// Settle request `id` with what `operation` produces, unless the worker
    /// ends first.
    fn spawn(
        &self,
        id: u64,
        operation: impl Future<Output = Result<Reply, Error>> + Send + 'static,
    ) -> AbortHandle {
        let sender = self.sender.clone();
        let terminated = self.shared.terminated().clone();
        self.runtime
            .spawn(async move {
                tokio::select! {
                    () = terminated.cancelled() => {}
                    result = operation => drop(sender.send(Message::Settle(id, result))),
                }
            })
            .abort_handle()
    }

    /// Like [`spawn`](Self::spawn), failing with an abort when the guest
    /// aborts the signal it registered as `seq`.
    fn spawn_abortable(
        &self,
        id: u64,
        seq: Option<u64>,
        operation: impl Future<Output = Result<Reply, Error>> + Send + 'static,
    ) {
        let token = CancellationToken::new();
        if let Some(seq) = seq {
            self.state
                .borrow_mut()
                .aborts
                .insert(seq, (id, token.clone()));
        }
        self.spawn(id, async move {
            tokio::select! {
                biased;
                () = token.cancelled() => Err(aborted()),
                result = operation => result,
            }
        });
    }

    /// Resolve or reject request `id`, keeping any resource it made.
    fn settle<'js>(
        &self,
        ctx: &Ctx<'js>,
        id: u64,
        result: Result<Reply, Error>,
    ) -> rquickjs::Result<()> {
        let result = result.map(|mut reply| {
            if let Some(keep) = reply.keep.take() {
                let mut state = self.state.borrow_mut();
                match keep {
                    Keep::FetchBody(fetch, body) => {
                        if let Some(entry) = state.fetches.get_mut(&fetch) {
                            entry.body = Some(Arc::new(tokio::sync::Mutex::new(body)));
                        }
                    }
                    Keep::Connection(conn, connection) => {
                        state.connections.insert(conn, connection);
                    }
                    Keep::Stream(stream, entry) => {
                        state.streams.insert(stream, entry);
                    }
                }
            }
            reply
        });
        let mut state = self.state.borrow_mut();
        // A timer that fired, or an abortable request that settled, leaves
        // nothing for the guest to cancel.
        state.timers.retain(|_, (request, _)| *request != id);
        state.aborts.retain(|_, (request, _)| *request != id);
        let pending = state.pending.remove(&id);
        drop(state);
        let Some((resolve, reject)) = pending else {
            return Ok(());
        };
        match result {
            Ok(reply) => {
                let array = Array::new(ctx.clone())?;
                match reply.value {
                    Some(value) => array.set(0, value.to_string())?,
                    None => array.set(0, rquickjs::Value::new_null(ctx.clone()))?,
                }
                match reply.bytes {
                    Some(bytes) => array.set(1, ArrayBuffer::new_copy(ctx.clone(), &bytes)?)?,
                    None => array.set(1, rquickjs::Value::new_null(ctx.clone()))?,
                }
                resolve.restore(ctx)?.call::<_, ()>((array,))
            }
            Err(error) => {
                let thrown = Exception::from_message(ctx.clone(), &error.to_string())?;
                let name = if error.code() == ErrorCode::Cancelled {
                    "AbortError"
                } else {
                    "Error"
                };
                thrown.set("name", name)?;
                thrown.set("code", error.code().as_str())?;
                reject.restore(ctx)?.call::<_, ()>((thrown,))
            }
        }
    }

    fn event(&self, method: &str, args: Json, bytes: Option<Bytes>) {
        match method {
            "log" => self.log(&args, bytes.as_deref().unwrap_or_default()),
            "worker.ready" => self.shared.settle(Ok(())),
            "worker.failed" => {
                let code = args.get("code").and_then(Json::as_str);
                let message = args
                    .get("message")
                    .and_then(Json::as_str)
                    .unwrap_or("worker signalled failure");
                self.shared.fail(Error::worker(code, message));
            }
            "timer.cancel" => {
                let timer = self.state.borrow_mut().timers.remove(&id_of(&args, "id"));
                if let Some((promise, task)) = timer {
                    task.abort();
                    self.state.borrow_mut().pending.remove(&promise);
                }
            }
            method if method.starts_with("call.") => self.call_event(method, &args, bytes),
            method if method.starts_with("fetch.") => self.fetch_event(method, &args),
            "kps.abort" => {
                let abort = self.state.borrow_mut().aborts.remove(&id_of(&args, "seq"));
                if let Some((_, token)) = abort {
                    token.cancel();
                }
            }
            _ => {}
        }
    }

    fn request(&self, id: u64, method: &str, args: Json, bytes: Option<Bytes>) {
        match method {
            "timer" => {
                let ms = args.get("ms").and_then(Json::as_f64).unwrap_or(0.0);
                let delay = Duration::from_millis(ms.clamp(0.0, 2_147_483_647.0) as u64);
                let task = self.spawn(id, async move {
                    tokio::time::sleep(delay).await;
                    Ok(Reply::default())
                });
                let timer = args.get("id").and_then(Json::as_u64).unwrap_or(0);
                self.state.borrow_mut().timers.insert(timer, (id, task));
            }
            method if method.starts_with("call.") => self.call(id, method, &args, bytes),
            method if method == "fetch" || method.starts_with("fetch.") => {
                self.fetch(id, method, &args, bytes);
            }
            method if method.starts_with("kps.") => self.kps(id, method, &args, bytes),
            method if method.starts_with("storage.") => self.storage(id, method, &args, bytes),
            _ => self.settle_soon(id, Err(unsupported(method))),
        }
    }

    fn storage(&self, id: u64, method: &str, args: &Json, bytes: Option<Bytes>) {
        let storage = self.storage.clone();
        let key = text(args, "key");
        let prefix = text(args, "prefix");
        let after = args.get("after").and_then(Json::as_str).map(str::to_owned);
        let operation: std::pin::Pin<Box<dyn Future<Output = Result<Reply, Error>> + Send>> =
            match method {
                "storage.get" => Box::pin(async move {
                    Ok(match storage.get(key).await? {
                        Some(value) => Reply {
                            value: Some(json!({"found": true})),
                            bytes: Some(value.into()),
                            keep: None,
                        },
                        None => Reply::value(json!({"found": false})),
                    })
                }),
                "storage.set" => Box::pin(async move {
                    storage.set(key, bytes.unwrap_or_default().to_vec()).await?;
                    Ok(Reply::default())
                }),
                "storage.delete" => Box::pin(async move {
                    storage.delete(key).await?;
                    Ok(Reply::default())
                }),
                "storage.has" => {
                    Box::pin(
                        async move { Ok(Reply::value(json!({"has": storage.has(key).await?}))) },
                    )
                }
                "storage.list" => Box::pin(async move {
                    let page = storage.list(prefix, after).await?;
                    Ok(Reply::value(json!({"keys": page.keys, "more": page.more})))
                }),
                "storage.clear" => Box::pin(async move {
                    storage.clear(prefix).await?;
                    Ok(Reply::default())
                }),
                _ => return self.settle_soon(id, Err(unsupported(method))),
            };
        self.spawn(id, operation);
    }
}
