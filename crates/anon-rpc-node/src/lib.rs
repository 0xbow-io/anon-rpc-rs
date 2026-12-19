#![cfg_attr(not(test), deny(clippy::unwrap_used))]

use std::{future::Future, sync::Arc};

use anon_rpc::{AnonRpcWorker, Body, Error, ErrorCode, RpcProvider, WorkerPool};
use anon_rpc_wire::{
    Failure, LogEntry, PoolGroup, PoolInit, ReplacingInit, RequestHead, ResponseHead, RpcCall,
    SpecifierInit, Starter, TorInit, WireError, WorkerSettings, WorkerStart, host, parse,
};
use bytes::Bytes;
use futures_util::future::BoxFuture;
use http::{Request, Response};
use napi::bindgen_prelude::{Buffer, Promise, within_runtime_if_available};
use napi::threadsafe_function::ThreadsafeFunction;
use napi_derive::napi;
use serde_json::Value as Json;

fn reject(code: ErrorCode, message: impl Into<String>, worker_code: Option<&str>) -> napi::Error {
    let failure = Failure::new(code, message, worker_code);
    napi::Error::from_reason(String::from_utf8_lossy(&anon_rpc_wire::render(&failure)).into_owned())
}

fn failure(error: Error) -> napi::Error {
    let failure = Failure::from(&error);
    napi::Error::from_reason(String::from_utf8_lossy(&anon_rpc_wire::render(&failure)).into_owned())
}

fn wire(error: WireError) -> napi::Error {
    reject(error.code(), error.message(), None)
}

fn unsupported(message: impl Into<String>) -> napi::Error {
    reject(ErrorCode::Unsupported, message, None)
}

type ProviderFn = ThreadsafeFunction<String, Promise<String>, String, napi::Status, false, true>;

struct JsProvider(ProviderFn);

impl RpcProvider for JsProvider {
    fn request<'a>(&'a self, method: &'a str, params: Json) -> BoxFuture<'a, Result<Json, Error>> {
        Box::pin(async move {
            let call = RpcCall {
                method: method.to_owned(),
                params,
            };
            let request = String::from_utf8_lossy(&anon_rpc_wire::render(&call)).into_owned();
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

fn starter(
    start: WorkerStart,
    bundle: Option<Buffer>,
    provider: Option<ProviderFn>,
) -> napi::Result<Starter> {
    let provider = provider.map(|p| Arc::new(JsProvider(p)) as Arc<dyn RpcProvider>);
    let bundle = bundle.map(|bundle| bundle.to_vec()).unwrap_or_default();
    start.starter(bundle, provider).map_err(wire)
}

type Operation<T> = Arc<host::Operation<T, Error>>;

fn start<T: Send + 'static>(
    work: impl Future<Output = Result<T, Error>> + Send + 'static,
) -> Operation<T> {
    host::Operation::start(
        |task| {
            within_runtime_if_available(|| tokio::spawn(task));
        },
        work,
    )
}

async fn join<T: Send + 'static>(operation: &Operation<T>) -> napi::Result<T> {
    operation.finished().await;
    let result = operation.take();
    result
        .ok_or_else(|| unsupported("the result was already taken"))?
        .map_err(failure)
}

#[napi]
pub struct NativeWorker {
    worker: AnonRpcWorker,
}

#[napi]
impl NativeWorker {
    #[napi(factory)]
    pub fn tor(init_json: String) -> napi::Result<Self> {
        let init: TorInit = parse(init_json.as_bytes(), "Tor configuration").map_err(wire)?;
        let config = init.config();
        Ok(Self {
            worker: within_runtime_if_available(|| AnonRpcWorker::tor(config)),
        })
    }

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

    #[napi]
    pub fn accept_log(&self) -> LogCall {
        let worker = self.worker.clone();
        LogCall(start(async move { worker.accept_log().await }))
    }

    #[napi]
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
        let request = request(&head, body)?;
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

    #[napi]
    pub fn close(&self) {
        self.worker.close();
    }
}

fn request(head: &str, body: Body) -> napi::Result<Request<Body>> {
    parse::<RequestHead>(head.as_bytes(), "request head")
        .and_then(|head| head.request(body))
        .map_err(wire)
}

#[napi]
pub struct NativePool {
    pool: WorkerPool,
}

#[napi]
impl NativePool {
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

#[napi]
pub struct LogCall(Operation<anon_rpc::LogEntry>);

#[napi]
impl LogCall {
    #[napi]
    pub async fn entry(&self) -> napi::Result<String> {
        let entry = LogEntry::new(&join(&self.0).await?);
        Ok(String::from_utf8_lossy(&anon_rpc_wire::render(&entry)).into_owned())
    }

    #[napi]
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
    #[napi]
    pub async fn write(&self, chunk: Buffer) -> napi::Result<()> {
        let writer = self
            .writer
            .as_ref()
            .ok_or_else(|| unsupported("the request body is already finished"))?;
        writer
            .write(Bytes::from(chunk.to_vec()))
            .await
            .map_err(failure)
    }

    #[napi]
    pub fn finish(&self) {
        self.writer.as_ref().inspect(|writer| writer.finish());
    }

    #[napi]
    pub fn abort(&self) {
        self.writer.as_ref().inspect(|writer| writer.abandon());
    }

    #[napi]
    pub async fn response(&self) -> napi::Result<NativeResponse> {
        join(&self.operation).await
    }

    #[napi]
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
    body: host::ResponseBody,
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
            body: host::ResponseBody::new(body),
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

    #[napi]
    pub async fn read(&self) -> napi::Result<Option<Buffer>> {
        let chunk = self.body.next().await.map_err(failure)?;
        Ok(chunk.map(|chunk| chunk.to_vec().into()))
    }

    #[napi]
    pub fn cancel(&self) {
        self.body.cancel();
    }
}
