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

mod executor;

use std::future::Future;
use std::sync::Arc;

use channel::{mpsc, oneshot};

use anon_rpc::{AnonRpcWorker, Body, Error, ErrorCode, Request, Response, WorkerPool};
use anon_rpc_wire::{
    Failure, LogEntry, NO_BUNDLE_HOST, PoolGroup, PoolInit, ReplacingInit, RequestHead,
    ResponseHead, SpecifierInit, Starter, TorInit, WireError, WorkerSettings, WorkerStart,
    host::{self, Canceller},
    parse,
};
use node_api::{
    Buffer, Either, Env, External, JsResult, Method, Name, Object, Promise, Tagged, Thrown, ToJs,
    Value, method,
};

use executor::{promise, spawn};

fn thrown(failure: &Failure) -> Thrown {
    Thrown::generic(String::from_utf8_lossy(&anon_rpc_wire::render(failure)).into_owned())
}

fn reject(code: ErrorCode, message: impl Into<String>) -> Thrown {
    thrown(&Failure::new(code, message, None))
}

fn failure(error: &Error) -> Thrown {
    thrown(&Failure::from(error))
}

fn wire(error: &WireError) -> Thrown {
    reject(error.code(), error.message())
}

fn unsupported(message: impl Into<String>) -> Thrown {
    reject(ErrorCode::Unsupported, message)
}

fn starter(start: WorkerStart, bundle: Option<Buffer>) -> JsResult<Starter> {
    let bundle = bundle.map(|bundle| bundle.0).unwrap_or_default();
    start.starter(&bundle).map_err(|error| wire(&error))
}

fn lost() -> Thrown {
    reject(
        ErrorCode::InternalError,
        "the operation ended without a result",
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
    spawn(Box::pin(async move {
        if let Some(task) = task {
            task.await;
        }
        outcome.finished().await;
        // Bound: one pass per join request; the loop ends when the call's handle drops.
        while let Some(reply) = requests.recv().await {
            let _ = reply.send(outcome.take());
        }
    }));
    Operation { canceller, joins }
}

async fn join<T: Send + 'static>(joins: mpsc::Sender<Join<T>>) -> JsResult<T> {
    let (reply, joined) = oneshot::channel();
    joins.send(reply).await.map_err(|_| lost())?;
    joined
        .await
        .map_err(|_| lost())?
        .ok_or_else(|| unsupported("the result was already taken"))?
        .map_err(|error| failure(&error))
}

struct Worker(AnonRpcWorker);

impl Tagged for Worker {
    const TAG: (u64, u64) = (0x6b1f_d2a4_93c0_5e17, 0x2d84_f0b6_7a19_c3e5);
}

struct Pool(WorkerPool);

impl Tagged for Pool {
    const TAG: (u64, u64) = (0xa47e_0c5b_d816_23f9, 0x91c3_5f2e_b07a_d468);
}

struct LogCall(Operation<anon_rpc::LogEntry>);

impl Tagged for LogCall {
    const TAG: (u64, u64) = (0x3e90_b7d1_5ac2_f084, 0xc6a1_28f5_e3d9_7b40);
}

impl Drop for LogCall {
    fn drop(&mut self) {
        self.0.cancel();
    }
}

struct FetchCall {
    operation: Operation<NativeResponse>,
    writer: Option<Arc<host::RequestBody>>,
}

impl Tagged for FetchCall {
    const TAG: (u64, u64) = (0xd25c_8e07_f4b3_196a, 0x5f0e_a7c4_82d1_b936);
}

impl Drop for FetchCall {
    fn drop(&mut self) {
        self.operation.cancel();
    }
}

impl FetchCall {
    fn abort(&self) {
        self.writer.as_deref().inspect(|writer| writer.abandon());
    }
}

struct NativeResponse {
    status: u16,
    headers: String,
    url: String,
    body: ResponseBody,
}

type Read = oneshot::Sender<Result<Option<Vec<u8>>, Error>>;

struct ResponseBody {
    reads: mpsc::Sender<Read>,
    canceller: Option<Canceller>,
    _worker: AnonRpcWorker,
}

impl ResponseBody {
    fn new(body: Body, worker: AnonRpcWorker) -> Self {
        let mut body = host::ResponseBody::new(body);
        let canceller = body.canceller();
        let (reads, mut requests) = mpsc::channel::<Read>(QUEUE_MAX);
        spawn(Box::pin(async move {
            // Bound: one pass per read request; the loop ends when the response drops.
            while let Some(reply) = requests.recv().await {
                let _ = reply.send(body.next().await);
            }
        }));
        Self {
            reads,
            canceller,
            _worker: worker,
        }
    }

    fn cancel(&self) {
        if let Some(canceller) = &self.canceller {
            canceller.cancel();
        }
    }
}

impl Drop for ResponseBody {
    fn drop(&mut self) {
        self.cancel();
    }
}

impl Tagged for ResponseBody {
    const TAG: (u64, u64) = (0x87f3_1a6c_0e5d_b2c9, 0xe419_d6b0_3c7f_8a25);
}

impl NativeResponse {
    fn new(response: Response, worker: AnonRpcWorker) -> Self {
        let (parts, body) = response.into_parts();
        let head = ResponseHead::new(&parts, 0);
        let mut headers = String::new();
        // Bound: one pass per header of the response head.
        for (index, (name, value)) in head.headers.iter().enumerate() {
            if index > 0 {
                headers.push('\n');
            }
            headers.push_str(name);
            headers.push('\n');
            headers.push_str(value);
        }
        Self {
            status: head.status,
            headers,
            url: head.url,
            body: ResponseBody::new(body, worker),
        }
    }
}

const STATUS: Name = Name::new("status\0");
const HEADERS: Name = Name::new("headers\0");
const URL: Name = Name::new("url\0");
const BODY: Name = Name::new("body\0");

impl ToJs for NativeResponse {
    fn to_js(self, env: Env) -> JsResult<Value> {
        let object = Object::with(
            env,
            [
                (STATUS, u32::from(self.status).to_js(env)?),
                (HEADERS, self.headers.to_js(env)?),
                (URL, self.url.to_js(env)?),
                (BODY, External(self.body).to_js(env)?),
            ],
        )?;
        Ok(object.into_value())
    }
}

fn tor(init_json: String) -> JsResult<External<Worker>> {
    let init: TorInit =
        parse(&init_json.into_bytes(), "Tor configuration").map_err(|error| wire(&error))?;
    Ok(External(Worker(AnonRpcWorker::tor(init.config()))))
}

fn direct() -> External<Worker> {
    External(Worker(AnonRpcWorker::direct_for_tests()))
}

fn from_address(init_json: String, _provider: Value) -> JsResult<()> {
    parse::<SpecifierInit>(&init_json.into_bytes(), "worker init").map_err(|error| wire(&error))?;
    Err(unsupported(NO_BUNDLE_HOST))
}

fn from_bundle(_bundle: Buffer, settings_json: String) -> JsResult<()> {
    parse::<WorkerSettings>(&settings_json.into_bytes(), "bundle init")
        .map_err(|error| wire(&error))?;
    Err(unsupported(NO_BUNDLE_HOST))
}

fn replacing(
    init_json: String,
    bundle: Option<Buffer>,
    _provider: Value,
) -> JsResult<External<Worker>> {
    let init: ReplacingInit =
        parse(&init_json.into_bytes(), "replacing worker init").map_err(|error| wire(&error))?;
    let options = init.options().map_err(|error| wire(&error))?;
    let start = starter(init.start, bundle)?;
    Ok(External(Worker(AnonRpcWorker::replacing(
        move || start(),
        options,
    ))))
}

fn worker_of(env: Env, worker: Value) -> JsResult<AnonRpcWorker> {
    External::<Worker>::with(env, worker, |worker| worker.0.clone())
}

fn ready(env: Env, worker: Value) -> JsResult<Promise> {
    let worker = worker_of(env, worker)?;
    promise(env, async move {
        worker.ready().await.map_err(|error| failure(&error))
    })
}

fn accept_log(env: Env, worker: Value) -> JsResult<External<LogCall>> {
    let worker = worker_of(env, worker)?;
    Ok(External(LogCall(start(async move {
        worker.accept_log().await
    }))))
}

fn fetch(
    env: Env,
    worker: Value,
    head: String,
    bytes: Option<Buffer>,
    streamed: bool,
) -> JsResult<External<FetchCall>> {
    let worker = worker_of(env, worker)?;
    let (writer, body) = if streamed {
        let (writer, body) = host::RequestBody::new();
        (Some(Arc::new(writer)), body)
    } else {
        (
            None,
            bytes.map_or_else(Body::empty, |bytes| Body::from(bytes.0)),
        )
    };
    let request = request(&head.into_bytes(), body)?;
    let failure = writer.as_deref().map(host::RequestBody::fetch_failure);
    let operation = start(async move {
        let response = worker.fetch(request).await.inspect_err(|error| {
            failure.inspect(|failure| failure.set(error));
        })?;
        Ok(NativeResponse::new(response, worker))
    });
    Ok(External(FetchCall { operation, writer }))
}

fn close(env: Env, worker: Value) -> JsResult<()> {
    External::<Worker>::with(env, worker, |worker| worker.0.close())
}

fn request(head: &[u8], body: Body) -> JsResult<Request> {
    parse::<RequestHead>(head, "request head")
        .and_then(|head| head.request(body))
        .map_err(|error| wire(&error))
}

fn create_pool(
    init_json: String,
    bundle: Option<Buffer>,
    _provider: Value,
) -> JsResult<External<Pool>> {
    let init: PoolInit =
        parse(&init_json.into_bytes(), "pool init").map_err(|error| wire(&error))?;
    let options = init.options().map_err(|error| wire(&error))?;
    let start = starter(init.start, bundle)?;
    let pool = WorkerPool::new(move || start(), options).map_err(|error| failure(&error))?;
    Ok(External(Pool(pool)))
}

fn group(env: Env, pool: Value, group_json: String) -> JsResult<External<Worker>> {
    let group: PoolGroup =
        parse(&group_json.into_bytes(), "pool group").map_err(|error| wire(&error))?;
    let idle_close = group.idle_close().map_err(|error| wire(&error))?;
    let worker = External::<Pool>::with(env, pool, |pool| match idle_close {
        Some(idle_close) => pool.0.group_with_idle_close(&group.key, idle_close),
        None => pool.0.group(&group.key),
    })?
    .map_err(|error| failure(&error))?;
    Ok(External(Worker(worker)))
}

fn close_pool(env: Env, pool: Value) -> JsResult<()> {
    External::<Pool>::with(env, pool, |pool| pool.0.close())
}

fn log_entry(env: Env, call: Value) -> JsResult<Promise> {
    let joins = External::<LogCall>::with(env, call, |call| call.0.joins.clone())?;
    promise(env, async move {
        let entry = LogEntry::new(&join(joins).await?);
        Ok(String::from_utf8_lossy(&anon_rpc_wire::render(&entry)).into_owned())
    })
}

fn cancel_log(env: Env, call: Value) -> JsResult<()> {
    External::<LogCall>::with(env, call, |call| call.0.cancel())
}

fn write(env: Env, call: Value, chunk: Buffer) -> JsResult<Promise> {
    let writer = External::<FetchCall>::with(env, call, |call| call.writer.clone())?;
    promise(env, async move {
        let writer = writer.ok_or_else(|| unsupported("the request body is already finished"))?;
        writer.write(chunk.0).await.map_err(|error| failure(&error))
    })
}

fn finish(env: Env, call: Value) -> JsResult<()> {
    External::<FetchCall>::with(env, call, |call| {
        call.writer.as_deref().inspect(|writer| writer.finish());
    })
}

fn abort(env: Env, call: Value) -> JsResult<()> {
    External::<FetchCall>::with(env, call, FetchCall::abort)
}

fn response(env: Env, call: Value) -> JsResult<Promise> {
    let joins = External::<FetchCall>::with(env, call, |call| call.operation.joins.clone())?;
    promise(env, join(joins))
}

fn cancel_fetch(env: Env, call: Value) -> JsResult<()> {
    External::<FetchCall>::with(env, call, |call| {
        call.operation.cancel();
        call.abort();
    })
}

fn read(env: Env, body: Value) -> JsResult<Promise> {
    let reads = External::<ResponseBody>::with(env, body, |body| body.reads.clone())?;
    promise(env, async move {
        let (reply, read) = oneshot::channel();
        reads.send(reply).await.map_err(|_| lost())?;
        let chunk = read
            .await
            .map_err(|_| lost())?
            .map_err(|error| failure(&error))?;
        Ok(chunk.map_or(Either::B(()), |chunk| Either::A(Buffer(chunk))))
    })
}

fn cancel_body(env: Env, body: Value) -> JsResult<()> {
    External::<ResponseBody>::with(env, body, ResponseBody::cancel)
}

const METHODS: &[Method] = &[
    method!("tor" => tor(String)),
    method!("direct" => direct()),
    method!("fromAddress" => from_address(String, Value)),
    method!("fromBundle" => from_bundle(Buffer, String)),
    method!("replacing" => replacing(String, Option<Buffer>, Value)),
    method!("ready" => env ready(Value)),
    method!("acceptLog" => env accept_log(Value)),
    method!("fetch" => env fetch(Value, String, Option<Buffer>, bool)),
    method!("close" => env close(Value)),
    method!("createPool" => create_pool(String, Option<Buffer>, Value)),
    method!("group" => env group(Value, String)),
    method!("closePool" => env close_pool(Value)),
    method!("logEntry" => env log_entry(Value)),
    method!("cancelLog" => env cancel_log(Value)),
    method!("write" => env write(Value, Buffer)),
    method!("finish" => env finish(Value)),
    method!("abort" => env abort(Value)),
    method!("response" => env response(Value)),
    method!("cancelFetch" => env cancel_fetch(Value)),
    method!("read" => env read(Value)),
    method!("cancelBody" => env cancel_body(Value)),
];

fn exports() -> [&'static [Method]; 1] {
    [METHODS]
}

node_api::module!(exports);
