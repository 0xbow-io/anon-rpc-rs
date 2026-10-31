//! The Node-API add-on behind `@0xbow/anon-rpc-rs-node`: `anon-rpc` workers
//! for the package's JavaScript facade, which owns the public API.
//!
//! A failure rejects with an `Error` whose message is a wire `Failure`, which
//! the facade turns into an `RpcError`. Config values, request heads and log
//! entries are the wire's JSON, parsed and rendered by `anon-rpc-wire`.

use std::{
    future::Future,
    io,
    sync::{Arc, Mutex},
};

use anon_rpc::{AnonRpcWorker, Body, Error, ErrorCode, RpcProvider, WorkerPool};
use anon_rpc_wire::{
    Failure, LogEntry, PoolGroup, PoolInit, ReplacingInit, RequestHead, ResponseHead, RpcCall,
    SpecifierInit, Starter, TorInit, WireError, WorkerSettings, WorkerStart, parse,
};
use bytes::Bytes;
use futures_util::future::BoxFuture;
use http::{Request, Response};
use http_body_util::BodyExt as _;
use napi::bindgen_prelude::{Buffer, Promise, within_runtime_if_available};
use napi::threadsafe_function::ThreadsafeFunction;
use napi_derive::napi;
use serde_json::Value as Json;
use tokio::{sync::mpsc, task::JoinHandle};
use tokio_util::sync::CancellationToken;

fn reject(code: ErrorCode, message: impl Into<String>, worker_code: Option<&str>) -> napi::Error {
    let failure = Failure::new(code, message, worker_code);
    napi::Error::from_reason(String::from_utf8(anon_rpc_wire::render(&failure)).unwrap())
}

fn failure(error: Error) -> napi::Error {
    let failure = Failure::from(&error);
    napi::Error::from_reason(String::from_utf8(anon_rpc_wire::render(&failure)).unwrap())
}

fn wire(error: WireError) -> napi::Error {
    reject(error.code(), error.message(), None)
}

fn unsupported(message: impl Into<String>) -> napi::Error {
    reject(ErrorCode::Unsupported, message, None)
}

fn cancelled() -> napi::Error {
    reject(ErrorCode::Cancelled, "operation cancelled", None)
}

fn lost() -> napi::Error {
    reject(
        ErrorCode::InternalError,
        "the operation ended without a result",
        None,
    )
}

/// The facade's provider: `(requestJson) => Promise<resultJson>`, where the
/// request is `{"method", "params"}`.
/// Weak, so a worker alone doesn't keep the Node process alive.
type ProviderFn = ThreadsafeFunction<String, Promise<String>, String, napi::Status, false, true>;

struct JsProvider(ProviderFn);

impl RpcProvider for JsProvider {
    fn request<'a>(&'a self, method: &'a str, params: Json) -> BoxFuture<'a, Result<Json, Error>> {
        Box::pin(async move {
            let call = RpcCall {
                method: method.to_owned(),
                params,
            };
            let request = String::from_utf8(anon_rpc_wire::render(&call)).unwrap();
            let promise = self
                .0
                .call_async(request)
                .await
                .map_err(|e| Error::provider(e.reason.clone()))?;
            let result = promise
                .await
                .map_err(|e| Error::provider(e.reason.clone()))?;
            serde_json::from_str(&result)
                .map_err(|_| Error::provider("the provider returned invalid JSON"))
        })
    }
}

/// The starter `start` describes, with the bundle bytes of a bundle start and
/// the provider a specifier start reads through.
fn starter(
    start: WorkerStart,
    bundle: Option<Buffer>,
    provider: Option<ProviderFn>,
) -> napi::Result<Starter> {
    let provider = provider.map(|p| Arc::new(JsProvider(p)) as Arc<dyn RpcProvider>);
    let bundle = bundle.map(|bundle| bundle.to_vec()).unwrap_or_default();
    start.starter(bundle, provider).map_err(wire)
}

/// Run `future` on the add-on's runtime.
fn run<F>(future: F) -> JoinHandle<F::Output>
where
    F: Future + Send + 'static,
    F::Output: Send + 'static,
{
    within_runtime_if_available(|| tokio::spawn(future))
}

/// Await `task`, taken once from `slot`.
async fn join<T>(slot: &Mutex<Option<JoinHandle<napi::Result<T>>>>) -> napi::Result<T> {
    let task = slot
        .lock()
        .unwrap()
        .take()
        .ok_or_else(|| unsupported("the result was already taken"))?;
    task.await.map_err(|_| lost())?
}

#[napi]
pub struct NativeWorker {
    worker: AnonRpcWorker,
}

#[napi]
impl NativeWorker {
    /// A Tor worker from a `TorInit` document.
    #[napi(factory)]
    pub fn tor(init_json: String) -> napi::Result<Self> {
        let init: TorInit = parse(init_json.as_bytes(), "Tor configuration").map_err(wire)?;
        let config = init.config();
        Ok(Self {
            worker: within_runtime_if_available(|| AnonRpcWorker::tor(config)),
        })
    }

    /// A worker from a `SpecifierInit` document, reading through `provider`.
    #[napi(factory)]
    pub fn from_address(
        init_json: String,
        #[napi(ts_arg_type = "(request: string) => Promise<string>")] provider: ProviderFn,
    ) -> napi::Result<Self> {
        let init = parse::<SpecifierInit>(init_json.as_bytes(), "worker init")
            .and_then(|init| init.worker_init(Arc::new(JsProvider(provider))))
            .map_err(wire)?;
        Ok(Self {
            worker: within_runtime_if_available(|| AnonRpcWorker::new(init)),
        })
    }

    /// A worker from `bundle` and a `WorkerSettings` document.
    #[napi(factory)]
    pub fn from_bundle(bundle: Buffer, settings_json: String) -> napi::Result<Self> {
        let init = parse::<WorkerSettings>(settings_json.as_bytes(), "bundle init")
            .and_then(WorkerSettings::bundle_init)
            .map_err(wire)?;
        let bundle = bundle.to_vec();
        Ok(Self {
            worker: within_runtime_if_available(|| AnonRpcWorker::from_bundle(bundle, init)),
        })
    }

    /// A replacing worker (SPEC §5.1) from a `ReplacingInit` document.
    #[napi(factory)]
    pub fn replacing(
        init_json: String,
        bundle: Option<Buffer>,
        #[napi(ts_arg_type = "((request: string) => Promise<string>) | undefined | null")]
        provider: Option<ProviderFn>,
    ) -> napi::Result<Self> {
        let init: ReplacingInit =
            parse(init_json.as_bytes(), "replacing worker init").map_err(wire)?;
        let options = init.options().map_err(wire)?;
        let start = starter(init.start, bundle, provider)?;
        Ok(Self {
            worker: within_runtime_if_available(|| {
                AnonRpcWorker::replacing(move || start(), options)
            }),
        })
    }

    #[napi]
    pub async fn ready(&self) -> napi::Result<()> {
        self.worker.ready().await.map_err(failure)
    }

    /// Take the next log entry.
    #[napi]
    pub fn accept_log(&self) -> LogCall {
        let worker = self.worker.clone();
        let token = CancellationToken::new();
        let cancel = token.clone();
        let task = run(async move {
            tokio::select! {
                () = cancel.cancelled() => Err(cancelled()),
                entry = worker.accept_log() => {
                    let entry = LogEntry::new(&entry.map_err(failure)?);
                    Ok(String::from_utf8(anon_rpc_wire::render(&entry)).unwrap())
                }
            }
        });
        LogCall {
            token,
            task: Mutex::new(Some(task)),
        }
    }

    /// Start a fetch. `head` is `{"method", "url", "headers", "redirect"}`;
    /// the body is `bytes`, or with `streamed` the chunks the caller writes.
    #[napi]
    pub fn fetch(
        &self,
        head: String,
        bytes: Option<Buffer>,
        streamed: bool,
    ) -> napi::Result<FetchCall> {
        let (writer, body) = if streamed {
            let (sender, receiver) = mpsc::channel::<Chunk>(1);
            let chunks = futures_util::stream::unfold(receiver, |mut receiver| async move {
                let chunk = receiver.recv().await?;
                Some((chunk, receiver))
            });
            (Some(sender), Body::from_stream(chunks))
        } else {
            (
                None,
                bytes.map_or_else(Body::empty, |bytes| Body::from(bytes.to_vec())),
            )
        };
        let request = request(&head, body)?;
        let worker = self.worker.clone();
        let token = CancellationToken::new();
        let cancel = token.clone();
        let task = run(async move {
            tokio::select! {
                () = cancel.cancelled() => Err(cancelled()),
                response = worker.fetch(request) => {
                    Ok(NativeResponse::new(response.map_err(failure)?, worker.clone()))
                }
            }
        });
        Ok(FetchCall {
            token,
            writer: Mutex::new(writer),
            task: Mutex::new(Some(task)),
        })
    }

    #[napi]
    pub fn close(&self) {
        self.worker.close();
    }
}

type Chunk = io::Result<Bytes>;

fn request(head: &str, body: Body) -> napi::Result<Request<Body>> {
    parse::<RequestHead>(head.as_bytes(), "request head")
        .and_then(|head| head.request(body))
        .map_err(wire)
}

/// A worker pool (SPEC §5.2).
#[napi]
pub struct NativePool {
    pool: WorkerPool,
}

#[napi]
impl NativePool {
    /// A pool from a `PoolInit` document.
    #[napi(factory)]
    pub fn create(
        init_json: String,
        bundle: Option<Buffer>,
        #[napi(ts_arg_type = "((request: string) => Promise<string>) | undefined | null")]
        provider: Option<ProviderFn>,
    ) -> napi::Result<Self> {
        let init: PoolInit = parse(init_json.as_bytes(), "pool init").map_err(wire)?;
        let options = init.options().map_err(wire)?;
        let start = starter(init.start, bundle, provider)?;
        let pool = within_runtime_if_available(|| WorkerPool::new(move || start(), options))
            .map_err(failure)?;
        Ok(Self { pool })
    }

    /// The group a `PoolGroup` document selects.
    #[napi]
    pub fn group(&self, group_json: String) -> napi::Result<NativeWorker> {
        let group: PoolGroup = parse(group_json.as_bytes(), "pool group").map_err(wire)?;
        let idle_close = group.idle_close().map_err(wire)?;
        let worker = within_runtime_if_available(|| match idle_close {
            Some(idle_close) => self.pool.group_with_idle_close(&group.key, idle_close),
            None => self.pool.group(&group.key),
        })
        .map_err(failure)?;
        Ok(NativeWorker { worker })
    }

    #[napi]
    pub fn close(&self) {
        self.pool.close();
    }
}

/// A pending log take.
#[napi]
pub struct LogCall {
    token: CancellationToken,
    task: Mutex<Option<JoinHandle<napi::Result<String>>>>,
}

#[napi]
impl LogCall {
    /// The entry as JSON, `{"level", "args"}`.
    #[napi]
    pub async fn entry(&self) -> napi::Result<String> {
        join(&self.task).await
    }

    /// Cancel the take, which then consumes no entry.
    #[napi]
    pub fn cancel(&self) {
        self.token.cancel();
    }
}

/// A fetch in flight.
#[napi]
pub struct FetchCall {
    token: CancellationToken,
    writer: Mutex<Option<mpsc::Sender<Chunk>>>,
    task: Mutex<Option<JoinHandle<napi::Result<NativeResponse>>>>,
}

#[napi]
impl FetchCall {
    /// Wait until the request takes `chunk` of a streamed body.
    #[napi]
    pub async fn write(&self, chunk: Buffer) -> napi::Result<()> {
        let sender = self.writer.lock().unwrap().clone();
        let sender = sender.ok_or_else(|| unsupported("the request body is finished"))?;
        sender
            .send(Ok(Bytes::from(chunk.to_vec())))
            .await
            .map_err(|_| {
                reject(
                    ErrorCode::Cancelled,
                    "the request no longer reads its body",
                    None,
                )
            })
    }

    /// End a streamed body.
    #[napi]
    pub fn finish(&self) {
        self.writer.lock().unwrap().take();
    }

    /// Fail a streamed body, which fails the fetch.
    #[napi]
    pub fn abort(&self) {
        if let Some(sender) = self.writer.lock().unwrap().take() {
            run(async move {
                let _ = sender
                    .send(Err(io::Error::other("request body aborted")))
                    .await;
            });
        }
    }

    /// The response, after its headers arrive.
    #[napi]
    pub async fn response(&self) -> napi::Result<NativeResponse> {
        join(&self.task).await
    }

    /// Cancel the fetch unless its headers have arrived.
    #[napi]
    pub fn cancel(&self) {
        self.token.cancel();
        self.abort();
    }
}

/// A response whose body the facade reads chunk by chunk.
#[napi]
pub struct NativeResponse {
    status: u16,
    headers: Vec<Vec<String>>,
    url: String,
    token: CancellationToken,
    body: tokio::sync::Mutex<Option<Body>>,
    // Dropping a worker's last clone closes it, which fails its unread
    // bodies; a response keeps its worker open for as long as it lives.
    _worker: AnonRpcWorker,
}

impl NativeResponse {
    fn new(response: Response<Body>, worker: AnonRpcWorker) -> Self {
        let (parts, body) = response.into_parts();
        let head = ResponseHead::new(&parts, 0);
        Self {
            status: head.status,
            headers: head
                .headers
                .into_iter()
                .map(|(name, value)| vec![name, value])
                .collect(),
            url: head.url,
            token: CancellationToken::new(),
            body: tokio::sync::Mutex::new(Some(body)),
            _worker: worker,
        }
    }
}

#[napi]
impl NativeResponse {
    #[napi(getter)]
    pub fn status(&self) -> u16 {
        self.status
    }

    #[napi(getter)]
    pub fn headers(&self) -> Vec<Vec<String>> {
        self.headers.clone()
    }

    #[napi(getter)]
    pub fn url(&self) -> String {
        self.url.clone()
    }

    /// The next chunk, or `null` at the end of the body.
    #[napi]
    pub async fn read(&self) -> napi::Result<Option<Buffer>> {
        let mut body = self.body.lock().await;
        loop {
            let Some(current) = body.as_mut() else {
                return if self.token.is_cancelled() {
                    Err(cancelled())
                } else {
                    Ok(None)
                };
            };
            let frame = tokio::select! {
                () = self.token.cancelled() => {
                    *body = None;
                    return Err(cancelled());
                }
                frame = current.frame() => frame,
            };
            match frame {
                None => *body = None,
                Some(Err(error)) => {
                    *body = None;
                    return Err(failure(error));
                }
                Some(Ok(frame)) => {
                    if let Ok(data) = frame.into_data()
                        && !data.is_empty()
                    {
                        return Ok(Some(data.to_vec().into()));
                    }
                }
            }
        }
    }

    /// Cancel the body's transfer.
    #[napi]
    pub fn cancel(&self) {
        self.token.cancel();
        if let Ok(mut body) = self.body.try_lock() {
            *body = None;
        }
    }
}
