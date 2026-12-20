#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]

use std::{future::Future, panic::AssertUnwindSafe};

use anon_rpc::{AnonRpcWorker, Body, Error, ErrorCode, Request, Response, WorkerPool};
use anon_rpc_wire::{
    Failure, LogEntry, NO_BUNDLE_HOST, PoolGroup, PoolInit, ReplacingInit, RequestHead,
    ResponseHead, SpecifierInit, Starter, TorInit, WireError, WorkerSettings, WorkerStart,
    host::{self, Canceller},
    parse,
};
use channel::{mpsc, oneshot};
use futures_util::FutureExt as _;
use napi::bindgen_prelude::{Buffer, Promise, within_runtime_if_available};
use napi::threadsafe_function::ThreadsafeFunction;
use napi_derive::napi;

fn reject(code: ErrorCode, message: impl Into<String>, worker_code: Option<&str>) -> napi::Error {
    let failure = Failure::new(code, message, worker_code);
    napi::Error::from_reason(String::from_utf8_lossy(&anon_rpc_wire::render(&failure)).into_owned())
}

fn failure(error: &Error) -> napi::Error {
    let failure = Failure::from(error);
    napi::Error::from_reason(String::from_utf8_lossy(&anon_rpc_wire::render(&failure)).into_owned())
}

fn wire(error: &WireError) -> napi::Error {
    reject(error.code(), error.message(), None)
}

fn unsupported(message: impl Into<String>) -> napi::Error {
    reject(ErrorCode::Unsupported, message, None)
}

async fn guarded<T>(work: impl Future<Output = napi::Result<T>>) -> napi::Result<T> {
    AssertUnwindSafe(work)
        .catch_unwind()
        .await
        .unwrap_or_else(|_| {
            Err(reject(
                ErrorCode::InternalError,
                "the add-on panicked",
                None,
            ))
        })
}

type ProviderFn = ThreadsafeFunction<String, Promise<String>, String, napi::Status, false, true>;

fn starter(
    start: WorkerStart,
    bundle: Option<Buffer>,
    provider: Option<ProviderFn>,
) -> napi::Result<Starter> {
    drop(provider);
    let bundle = bundle.map(Vec::from).unwrap_or_default();
    start.starter(&bundle).map_err(|error| wire(&error))
}

fn lost() -> napi::Error {
    reject(
        ErrorCode::InternalError,
        "the operation ended without a result",
        None,
    )
}

const QUEUE_MAX: u32 = 64;

const _: () = assert!(QUEUE_MAX as usize == host::WAITERS_MAX);

type Join<T> = oneshot::Sender<Option<Result<T, Error>>>;

struct Operation<T> {
    canceller: Canceller,
    joins: mpsc::Sender<Join<T>>,
}

impl<T> Operation<T> {
    fn cancel(&self) {
        self.canceller.cancel();
    }
}

fn start<T: Send + 'static>(
    work: impl Future<Output = Result<T, Error>> + Send + 'static,
) -> Operation<T> {
    let mut task = None;
    let operation = host::Operation::start(|work| task = Some(work), work);
    let (canceller, mut outcome) = operation.into_parts();
    let (joins, mut requests) = mpsc::channel::<Join<T>>(QUEUE_MAX);
    within_runtime_if_available(|| {
        tokio::spawn(async move {
            if let Some(task) = task {
                task.await;
            }
            outcome.finished().await;
            // Bound: one pass per join request; the loop ends when the call's handle drops.
            while let Some(reply) = requests.recv().await {
                let _ = reply.send(outcome.take());
            }
        })
    });
    Operation { canceller, joins }
}

async fn join<T: Send + 'static>(operation: &Operation<T>) -> napi::Result<T> {
    let (reply, joined) = oneshot::channel();
    operation.joins.send(reply).await.map_err(|_| lost())?;
    joined
        .await
        .map_err(|_| lost())?
        .ok_or_else(|| unsupported("the result was already taken"))?
        .map_err(|error| failure(&error))
}

#[napi]
pub struct NativeWorker {
    worker: AnonRpcWorker,
}

#[napi]
impl NativeWorker {
    #[napi(factory, catch_unwind)]
    pub fn tor(init_json: String) -> napi::Result<Self> {
        let init: TorInit =
            parse(&init_json.into_bytes(), "Tor configuration").map_err(|error| wire(&error))?;
        let config = init.config();
        Ok(Self {
            worker: within_runtime_if_available(|| AnonRpcWorker::tor(config)),
        })
    }
    #[napi(factory, catch_unwind)]
    pub fn from_address(
        init_json: String,
        #[napi(ts_arg_type = "(request: string) => Promise<string>")] provider: ProviderFn,
    ) -> napi::Result<Self> {
        drop(provider);
        parse::<SpecifierInit>(&init_json.into_bytes(), "worker init")
            .map_err(|error| wire(&error))?;
        Err(unsupported(NO_BUNDLE_HOST))
    }
    #[napi(factory, catch_unwind)]
    pub fn from_bundle(bundle: Buffer, settings_json: String) -> napi::Result<Self> {
        drop(bundle);
        parse::<WorkerSettings>(&settings_json.into_bytes(), "bundle init")
            .map_err(|error| wire(&error))?;
        Err(unsupported(NO_BUNDLE_HOST))
    }
    #[napi(factory, catch_unwind)]
    pub fn replacing(
        init_json: String,
        bundle: Option<Buffer>,
        #[napi(ts_arg_type = "((request: string) => Promise<string>) | undefined | null")]
        provider: Option<ProviderFn>,
    ) -> napi::Result<Self> {
        let init: ReplacingInit = parse(&init_json.into_bytes(), "replacing worker init")
            .map_err(|error| wire(&error))?;
        let options = init.options().map_err(|error| wire(&error))?;
        let start = starter(init.start, bundle, provider)?;
        Ok(Self {
            worker: within_runtime_if_available(|| {
                AnonRpcWorker::replacing(move || start(), options)
            }),
        })
    }

    #[napi(catch_unwind)]
    pub async fn ready(&self) -> napi::Result<()> {
        guarded(async { self.worker.ready().await.map_err(|error| failure(&error)) }).await
    }

    #[napi(catch_unwind)]
    pub fn accept_log(&self) -> LogCall {
        let worker = self.worker.clone();
        LogCall(start(async move { worker.accept_log().await }))
    }
    #[napi(catch_unwind)]
    pub fn fetch(
        &self,
        head: String,
        bytes: Option<Buffer>,
        streamed: bool,
    ) -> napi::Result<FetchCall> {
        let (writer, body) = if streamed {
            let (writer, body) = host::RequestBody::new();
            (Some(writer), body)
        } else {
            (
                None,
                bytes.map_or_else(Body::empty, |bytes| Body::from(bytes.to_vec())),
            )
        };
        let request = request(&head.into_bytes(), body)?;
        let worker = self.worker.clone();
        let failure = writer.as_ref().map(host::RequestBody::fetch_failure);
        let operation = start(async move {
            let response = worker.fetch(request).await.inspect_err(|error| {
                failure.inspect(|failure| failure.set(error));
            })?;
            Ok(NativeResponse::new(response, worker))
        });
        Ok(FetchCall { operation, writer })
    }

    #[napi(catch_unwind)]
    pub fn close(&self) {
        self.worker.close();
    }
}

fn request(head: &[u8], body: Body) -> napi::Result<Request> {
    parse::<RequestHead>(head, "request head")
        .and_then(|head| head.request(body))
        .map_err(|error| wire(&error))
}

#[napi]
pub struct NativePool {
    pool: WorkerPool,
}

#[napi]
impl NativePool {
    #[napi(factory, catch_unwind)]
    pub fn create(
        init_json: String,
        bundle: Option<Buffer>,
        #[napi(ts_arg_type = "((request: string) => Promise<string>) | undefined | null")]
        provider: Option<ProviderFn>,
    ) -> napi::Result<Self> {
        let init: PoolInit =
            parse(&init_json.into_bytes(), "pool init").map_err(|error| wire(&error))?;
        let options = init.options().map_err(|error| wire(&error))?;
        let start = starter(init.start, bundle, provider)?;
        let pool = within_runtime_if_available(|| WorkerPool::new(move || start(), options))
            .map_err(|error| failure(&error))?;
        Ok(Self { pool })
    }
    #[napi(catch_unwind)]
    pub fn group(&self, group_json: String) -> napi::Result<NativeWorker> {
        let group: PoolGroup =
            parse(&group_json.into_bytes(), "pool group").map_err(|error| wire(&error))?;
        let idle_close = group.idle_close().map_err(|error| wire(&error))?;
        let worker = within_runtime_if_available(|| match idle_close {
            Some(idle_close) => self.pool.group_with_idle_close(&group.key, idle_close),
            None => self.pool.group(&group.key),
        })
        .map_err(|error| failure(&error))?;
        Ok(NativeWorker { worker })
    }

    #[napi(catch_unwind)]
    pub fn close(&self) {
        self.pool.close();
    }
}

#[napi]
pub struct LogCall(Operation<anon_rpc::LogEntry>);

#[napi]
impl LogCall {
    #[napi(catch_unwind)]
    pub async fn entry(&self) -> napi::Result<String> {
        guarded(async {
            let entry = LogEntry::new(&join(&self.0).await?);
            Ok(String::from_utf8_lossy(&anon_rpc_wire::render(&entry)).into_owned())
        })
        .await
    }

    #[napi(catch_unwind)]
    pub fn cancel(&self) {
        self.0.cancel();
    }
}

impl Drop for LogCall {
    fn drop(&mut self) {
        self.0.cancel();
    }
}

#[napi]
pub struct FetchCall {
    operation: Operation<NativeResponse>,
    writer: Option<host::RequestBody>,
}

#[napi]
impl FetchCall {
    #[napi(catch_unwind)]
    pub async fn write(&self, chunk: Buffer) -> napi::Result<()> {
        guarded(async {
            let writer = self
                .writer
                .as_ref()
                .ok_or_else(|| unsupported("the request body is already finished"))?;
            writer
                .write(chunk.to_vec())
                .await
                .map_err(|error| failure(&error))
        })
        .await
    }

    #[napi(catch_unwind)]
    pub fn finish(&self) {
        self.writer.as_ref().inspect(|writer| writer.finish());
    }

    #[napi(catch_unwind)]
    pub fn abort(&self) {
        self.writer.as_ref().inspect(|writer| writer.abandon());
    }

    #[napi(catch_unwind)]
    pub async fn response(&self) -> napi::Result<NativeResponse> {
        guarded(async { join(&self.operation).await }).await
    }

    #[napi(catch_unwind)]
    pub fn cancel(&self) {
        self.operation.cancel();
        self.abort();
    }
}

impl Drop for FetchCall {
    fn drop(&mut self) {
        self.operation.cancel();
    }
}

#[napi]
pub struct NativeResponse {
    status: u16,
    headers: Vec<Vec<String>>,
    url: String,
    reads: mpsc::Sender<Read>,
    canceller: Option<Canceller>,
    _worker: AnonRpcWorker,
}

type Read = oneshot::Sender<Result<Option<Vec<u8>>, Error>>;

fn reader(body: Body) -> (mpsc::Sender<Read>, Option<Canceller>) {
    let mut body = host::ResponseBody::new(body);
    let canceller = body.canceller();
    let (reads, mut requests) = mpsc::channel::<Read>(QUEUE_MAX);
    within_runtime_if_available(|| {
        tokio::spawn(async move {
            // Bound: one pass per read request; the loop ends when the response drops.
            while let Some(reply) = requests.recv().await {
                let _ = reply.send(body.next().await);
            }
        })
    });
    (reads, canceller)
}

impl NativeResponse {
    fn new(response: Response, worker: AnonRpcWorker) -> Self {
        let (parts, body) = response.into_parts();
        let head = ResponseHead::new(&parts, 0);
        let (reads, canceller) = reader(body);
        Self {
            status: head.status,
            headers: head
                .headers
                .into_iter()
                .map(|(name, value)| vec![name, value])
                .collect(),
            url: head.url,
            reads,
            canceller,
            _worker: worker,
        }
    }
}

#[napi]
impl NativeResponse {
    #[napi(getter, catch_unwind)]
    pub fn status(&self) -> u16 {
        self.status
    }

    #[napi(getter, catch_unwind)]
    pub fn headers(&self) -> Vec<Vec<String>> {
        self.headers.clone()
    }

    #[napi(getter, catch_unwind)]
    pub fn url(&self) -> String {
        self.url.clone()
    }

    #[napi(catch_unwind)]
    pub async fn read(&self) -> napi::Result<Option<Buffer>> {
        guarded(async {
            let (reply, read) = oneshot::channel();
            self.reads.send(reply).await.map_err(|_| lost())?;
            let chunk = read
                .await
                .map_err(|_| lost())?
                .map_err(|error| failure(&error))?;
            Ok(chunk.map(Buffer::from))
        })
        .await
    }

    #[napi(catch_unwind)]
    pub fn cancel(&self) {
        if let Some(canceller) = &self.canceller {
            canceller.cancel();
        }
    }
}

impl Drop for NativeResponse {
    fn drop(&mut self) {
        self.cancel();
    }
}
