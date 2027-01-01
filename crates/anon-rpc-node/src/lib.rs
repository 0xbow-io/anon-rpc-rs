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

use std::future::{Future, poll_fn};
use std::pin::pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Waker};

use channel::{mpsc, oneshot};

use anon_rpc::{AnonRpcWorker, Body, Error, ErrorCode, Request, Response, WorkerPool};
use anon_rpc_wire::{
    Failure, LogEntry, NoxInit, NymInit, PoolGroup, PoolInit, ReplacingInit, RequestHead, Start,
    Starter, TorInit, WireError, WorkerStart,
    host::{self, Canceller},
    parse,
};
use node_api::{
    Buffer, Either, Env, External, JsResult, Method, Name, Object, Promise, Tagged, Thrown, ToJs,
    Value, method,
};

use executor::{Home, promise};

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

fn starter(start: WorkerStart) -> JsResult<Starter> {
    start.starter().map_err(|error| wire(&error))
}

fn parsed_start(start: WorkerStart) -> JsResult<Start> {
    start.start().map_err(|error| wire(&error))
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
    home: Home,
    canceller: Canceller,
    joins: mpsc::Sender<Join<T>>,
}

impl<T> Operation<T> {
    fn cancel(&self) {
        self.canceller.cancel();
    }
}

fn start<T: Send + 'static>(
    home: Home,
    work: impl Future<Output = Result<T, Error>> + Send + 'static,
) -> Operation<T> {
    let mut task = None;
    let operation = host::Operation::start(
        |work| {
            task = Some(work);
            Ok(())
        },
        work,
    );
    let (canceller, mut outcome) = operation.into_parts();
    let (joins, mut requests) = mpsc::channel::<Join<T>>(QUEUE_MAX);
    let _ = home.spawn(Box::pin(async move {
        if let Some(task) = task {
            task.await;
        }
        outcome.finished().await;
        // Bound: one pass per join request; the loop ends when the call's handle drops.
        while let Some(reply) = requests.recv().await {
            let _ = reply.send(outcome.take());
        }
    }));
    Operation {
        home,
        canceller,
        joins,
    }
}

async fn join<T: Send + 'static>(mut joins: mpsc::Sender<Join<T>>) -> JsResult<T> {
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
    in_hand: InHand,
    body: ResponseBody,
}

const CHUNKS_IN_HAND_MAX: u32 = 16;

#[derive(Default)]
struct InHand {
    bytes: Vec<u8>,
    ended: bool,
}

fn in_hand(body: &mut host::ResponseBody) -> InHand {
    let mut held = InHand::default();
    let mut context = Context::from_waker(Waker::noop());
    // Bound: at most CHUNKS_IN_HAND_MAX polls; a pending, failed or ended body stops sooner,
    // and a later read reports a failure again.
    for _ in 0..CHUNKS_IN_HAND_MAX {
        match pin!(body.next()).as_mut().poll(&mut context) {
            Poll::Ready(Ok(Some(chunk))) if held.bytes.is_empty() => held.bytes = chunk,
            Poll::Ready(Ok(Some(chunk))) => held.bytes.extend_from_slice(&chunk),
            Poll::Ready(Ok(None)) => {
                held.ended = true;
                break;
            }
            Poll::Ready(Err(_)) | Poll::Pending => break,
        }
    }
    held
}

type Read = oneshot::Sender<Result<Option<Vec<u8>>, Error>>;

struct ResponseBody {
    home: Home,
    reads: Option<mpsc::Sender<Read>>,
    canceller: Option<Canceller>,
    cancelled: AtomicBool,
    _worker: AnonRpcWorker,
}

impl ResponseBody {
    fn new(mut body: host::ResponseBody, ended: bool, worker: AnonRpcWorker) -> Self {
        let canceller = body.canceller();
        let home = Home::of(&worker);
        if ended {
            return Self {
                home,
                reads: None,
                canceller,
                cancelled: AtomicBool::new(false),
                _worker: worker,
            };
        }
        let (reads, mut requests) = mpsc::channel::<Read>(QUEUE_MAX);
        let _ = home.spawn(Box::pin(async move {
            // Bound: one pass per read request; the loop ends when the response drops.
            while let Some(reply) = poll_fn(|cx| {
                body.drop_if_cancelled(cx);
                requests.poll_recv(cx)
            })
            .await
            {
                let _ = reply.send(body.next().await);
            }
        }));
        Self {
            home,
            reads: Some(reads),
            canceller,
            cancelled: AtomicBool::new(false),
            _worker: worker,
        }
    }

    fn cancel(&self) {
        self.cancelled.store(true, Ordering::Release);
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
        let mut headers = String::new();
        // Bound: one pass per header of the response head.
        for (index, (name, value)) in parts.headers.iter().enumerate() {
            if index > 0 {
                headers.push('\n');
            }
            headers.push_str(name);
            headers.push('\n');
            headers.push_str(&String::from_utf8_lossy(value));
        }
        let mut body = host::ResponseBody::new(body);
        let in_hand = in_hand(&mut body);
        let ended = in_hand.ended;
        Self {
            status: parts.status,
            headers,
            url: parts.url,
            in_hand,
            body: ResponseBody::new(body, ended, worker),
        }
    }
}

const STATUS: Name = Name::new("status\0");
const HEADERS: Name = Name::new("headers\0");
const URL: Name = Name::new("url\0");
const BODY: Name = Name::new("body\0");
const CHUNK: Name = Name::new("chunk\0");
const ENDED: Name = Name::new("ended\0");

impl ToJs for NativeResponse {
    fn to_js(self, env: Env) -> JsResult<Value> {
        let object = Object::with(
            env,
            [
                (STATUS, u32::from(self.status).to_js(env)?),
                (HEADERS, self.headers.to_js(env)?),
                (URL, self.url.to_js(env)?),
                (BODY, External(self.body).to_js(env)?),
                (
                    CHUNK,
                    if self.in_hand.bytes.is_empty() {
                        ().to_js(env)?
                    } else {
                        Buffer(self.in_hand.bytes).to_js(env)?
                    },
                ),
                (ENDED, self.in_hand.ended.to_js(env)?),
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

fn nym(init_json: String) -> JsResult<External<Worker>> {
    let init: NymInit =
        parse(&init_json.into_bytes(), "Nym configuration").map_err(|error| wire(&error))?;
    let config = init.config().map_err(|error| wire(&error))?;
    Ok(External(Worker(AnonRpcWorker::nym(config))))
}

fn nox(init_json: String) -> JsResult<External<Worker>> {
    let init: NoxInit =
        parse(&init_json.into_bytes(), "Nox configuration").map_err(|error| wire(&error))?;
    let config = init.config().map_err(|error| wire(&error))?;
    Ok(External(Worker(AnonRpcWorker::nox(config))))
}

fn direct() -> External<Worker> {
    External(Worker(AnonRpcWorker::direct_for_tests()))
}

fn replacing(init_json: String) -> JsResult<External<Worker>> {
    let init: ReplacingInit =
        parse(&init_json.into_bytes(), "replacing worker init").map_err(|error| wire(&error))?;
    let options = init.options().map_err(|error| wire(&error))?;
    let start = parsed_start(init.start)?;
    Ok(External(Worker(AnonRpcWorker::replacing_on_loop(
        move |net| start.worker_on(net),
        options,
    ))))
}

fn worker_of(env: Env, worker: Value) -> JsResult<AnonRpcWorker> {
    External::<Worker>::with(env, worker, |worker| worker.0.clone())
}

fn ready(env: Env, worker: Value) -> JsResult<Promise> {
    let worker = worker_of(env, worker)?;
    promise(env, &Home::of(&worker), async move {
        worker.ready().await.map_err(|error| failure(&error))
    })
}

fn accept_log(env: Env, worker: Value) -> JsResult<External<LogCall>> {
    let worker = worker_of(env, worker)?;
    let home = Home::of(&worker);
    Ok(External(LogCall(start(home, async move {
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
    let operation = start(Home::of(&worker), async move {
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

fn create_pool(init_json: String) -> JsResult<External<Pool>> {
    let init: PoolInit =
        parse(&init_json.into_bytes(), "pool init").map_err(|error| wire(&error))?;
    let options = init.options().map_err(|error| wire(&error))?;
    let start = starter(init.start)?;
    let pool = WorkerPool::new(move || start(), options).map_err(|error| failure(&error))?;
    Ok(External(Pool(pool)))
}

fn group(env: Env, pool: Value, group_json: String) -> JsResult<External<Worker>> {
    let group: PoolGroup =
        parse(&group_json.into_bytes(), "pool group").map_err(|error| wire(&error))?;
    let options = group.options().map_err(|error| wire(&error))?;
    let worker = External::<Pool>::with(env, pool, |pool| pool.0.group_with(&group.key, options))?
        .map_err(|error| failure(&error))?;
    Ok(External(Worker(worker)))
}

fn close_pool(env: Env, pool: Value) -> JsResult<()> {
    External::<Pool>::with(env, pool, |pool| pool.0.close())
}

fn log_entry(env: Env, call: Value) -> JsResult<Promise> {
    let (home, joins) = External::<LogCall>::with(env, call, |call| {
        (call.0.home.clone(), call.0.joins.clone())
    })?;
    promise(env, &home, async move {
        let entry = LogEntry::new(&join(joins).await?);
        Ok(String::from_utf8_lossy(&anon_rpc_wire::render(&entry)).into_owned())
    })
}

fn cancel_log(env: Env, call: Value) -> JsResult<()> {
    External::<LogCall>::with(env, call, |call| call.0.cancel())
}

fn write(env: Env, call: Value, chunk: Buffer) -> JsResult<Promise> {
    let (home, writer) = External::<FetchCall>::with(env, call, |call| {
        (call.operation.home.clone(), call.writer.clone())
    })?;
    promise(env, &home, async move {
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
    let (home, joins) = External::<FetchCall>::with(env, call, |call| {
        (call.operation.home.clone(), call.operation.joins.clone())
    })?;
    promise(env, &home, join(joins))
}

fn cancel_fetch(env: Env, call: Value) -> JsResult<()> {
    External::<FetchCall>::with(env, call, |call| {
        call.operation.cancel();
        call.abort();
    })
}

fn read(env: Env, body: Value) -> JsResult<Promise> {
    let (home, mut reads, cancelled) = External::<ResponseBody>::with(env, body, |body| {
        (
            body.home.clone(),
            body.reads.clone(),
            body.cancelled.load(Ordering::Acquire),
        )
    })?;
    promise(env, &home, async move {
        let Some(reads) = reads.as_mut() else {
            if cancelled {
                return Err(reject(ErrorCode::Cancelled, "operation cancelled"));
            }
            return Ok(Either::B(()));
        };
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
    method!("nym" => nym(String)),
    method!("nox" => nox(String)),
    method!("direct" => direct()),
    method!("replacing" => replacing(String)),
    method!("ready" => env ready(Value)),
    method!("acceptLog" => env accept_log(Value)),
    method!("fetch" => env fetch(Value, String, Option<Buffer>, bool)),
    method!("close" => env close(Value)),
    method!("createPool" => create_pool(String)),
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
