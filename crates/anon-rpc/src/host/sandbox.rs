//! The QuickJS sandbox a worker bundle runs in, on a thread of its own, and
//! the bridge that serves its capability API (§7 to §13).
//!
//! The guest's platform is `prelude.guest.js`, shared with node-harness. It
//! reaches the host through four functions, which it captures and deletes
//! from the global object: `__host_send(method, json, bytes)` for events,
//! `__host_request(method, json, bytes)` for requests answered with a
//! promise of `[json, bytes]`, and the synchronous `__host_random` and
//! `__host_url`. Every capability is a request or an event; the guest has no
//! other filesystem, network or host object.

use std::{
    cell::{Cell, RefCell},
    collections::{HashMap, VecDeque},
    future::Future,
    panic::AssertUnwindSafe,
    rc::Rc,
    sync::Arc,
    time::{Duration, Instant},
};

use bytes::Bytes;
use http::{HeaderName, HeaderValue, Method, Request, Response, StatusCode, Uri};
use http_body_util::BodyExt as _;
use rquickjs::{
    Array, ArrayBuffer, Context, Ctx, Exception, Function, Object, Persistent, Promise, Runtime,
    TypedArray, function::Opt,
};
use serde_json::{Value as Json, json};
use tokio::{
    runtime::Handle,
    sync::{mpsc, oneshot},
    task::AbortHandle,
};
use tokio_util::sync::CancellationToken;

use super::{
    Settings, Value,
    pipe::{self, Writer},
    storage::Storage,
};
use crate::{
    AnonRpcWorker, Body, Error, ErrorCode, LogArg, LogEntry, LogLevel, Redirect, ResponseUrl,
    kps::{self, CloseInfo, Connection, KpsAddr, Reason, Stream},
    worker::Shared,
};

/// The guest platform, shared with node-harness.
const PRELUDE: &str = include_str!("prelude.guest.js");

/// The guest's heap.
const HEAP_BYTES: usize = 64 * 1024 * 1024;
/// How long guest code may run in one entry before it is interrupted.
const DEADLINE: Duration = Duration::from_secs(5);
/// QuickJS's stack budget, within the thread's stack, so that runaway
/// recursion is a guest exception.
const STACK_BYTES: usize = 1024 * 1024;
const THREAD_STACK_BYTES: usize = 8 * 1024 * 1024;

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
    aborts: HashMap<u64, CancellationToken>,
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

/// The deadline of the current guest entry.
#[derive(Default)]
struct Clock {
    deadline: Cell<Option<Instant>>,
    expired: Cell<bool>,
}

/// Run `bundle` in a new sandbox on a thread of its own.
pub(crate) fn start(
    bundle: Vec<u8>,
    name: String,
    settings: Settings,
    receiver: mpsc::UnboundedReceiver<Message>,
    sender: mpsc::UnboundedSender<Message>,
    shared: Arc<Shared>,
    runtime: Handle,
) {
    let terminated = shared.terminated().clone();
    let shutdown = sender.clone();
    runtime.spawn(async move {
        terminated.cancelled().await;
        let _ = shutdown.send(Message::Shutdown);
    });
    let network = AnonRpcWorker::plain(settings.allow_private_networks);
    let storage = Storage::new(settings.storage_dir, name);
    let config = settings.config;
    let guest_shared = shared.clone();
    let thread = std::thread::Builder::new()
        .name("anon-rpc-worker".to_owned())
        .stack_size(THREAD_STACK_BYTES)
        .spawn(move || {
            let shared = guest_shared.clone();
            let host = Host {
                state: RefCell::default(),
                ready: RefCell::default(),
                shared: guest_shared,
                runtime,
                sender,
                network,
                storage,
            };
            let run = std::panic::catch_unwind(AssertUnwindSafe(|| {
                run(host, &bundle, config, receiver);
            }));
            if run.is_err() {
                shared.fail(Error::new(
                    ErrorCode::InternalError,
                    "the worker sandbox failed",
                ));
            }
        });
    if let Err(e) = thread {
        shared.fail(Error::new(
            ErrorCode::InternalError,
            format!("cannot start the worker sandbox: {e}"),
        ));
    }
}

fn run(
    host: Host,
    bundle: &[u8],
    config: Option<Value>,
    mut receiver: mpsc::UnboundedReceiver<Message>,
) {
    let shared = host.shared.clone();
    let internal =
        |e: rquickjs::Error| Error::new(ErrorCode::InternalError, format!("worker sandbox: {e}"));
    let runtime = match Runtime::new() {
        Ok(runtime) => runtime,
        Err(e) => return shared.fail(internal(e)),
    };
    runtime.set_memory_limit(HEAP_BYTES);
    runtime.set_max_stack_size(STACK_BYTES);
    let clock = Rc::new(Clock::default());
    {
        let clock = clock.clone();
        let terminated = shared.terminated().clone();
        runtime.set_interrupt_handler(Some(Box::new(move || {
            if terminated.is_cancelled() {
                return true;
            }
            match clock.deadline.get() {
                Some(deadline) if Instant::now() >= deadline => {
                    clock.expired.set(true);
                    true
                }
                _ => false,
            }
        })));
    }
    let context = match Context::full(&runtime) {
        Ok(context) => context,
        Err(e) => return shared.fail(internal(e)),
    };
    let sandbox = Sandbox {
        runtime,
        context,
        clock,
        host: Rc::new(host),
    };

    sandbox.boot(bundle, config);
    while !shared.terminated().is_cancelled() {
        match receiver.blocking_recv() {
            None | Some(Message::Shutdown) => break,
            Some(message) => sandbox.handle(message),
        }
    }
    // Release every value held for the guest before the runtime that owns
    // them, and every resource with them.
    drop(std::mem::take(&mut *sandbox.host.state.borrow_mut()));
    sandbox.host.ready.borrow_mut().clear();
}

struct Sandbox {
    runtime: Runtime,
    context: Context,
    clock: Rc<Clock>,
    host: Rc<Host>,
}

impl Sandbox {
    /// Install the platform, then evaluate the hash-checked bundle.
    fn boot(&self, bundle: &[u8], config: Option<Value>) {
        let host = self.host.clone();
        self.enter(|ctx| {
            install(ctx, &host, config.as_ref())?;
            ctx.eval::<(), _>(PRELUDE)?;
            let globals = ctx.globals();
            let hook: Function = globals.get("__onCallAbort")?;
            host.state.borrow_mut().on_call_abort = Some(Persistent::save(ctx, hook));
            globals.remove("__onCallAbort")?;
            Ok(())
        });
        if self.host.shared.terminated().is_cancelled() {
            return;
        }
        self.enter(|ctx| ctx.eval::<(), _>(bundle.to_vec()));
    }

    fn handle(&self, message: Message) {
        match message {
            Message::Call(call) => self.host.offer(call),
            Message::CallDropped(id) => {
                let hook = {
                    let mut state = self.host.state.borrow_mut();
                    if let Some(index) = state.calls.iter().position(|call| call.id == id) {
                        state.calls.remove(index);
                        None
                    } else if state.in_flight.remove(&id).is_some() {
                        state.on_call_abort.clone()
                    } else {
                        None
                    }
                };
                if let Some(hook) = hook {
                    self.enter(|ctx| hook.restore(ctx)?.call::<_, ()>((id,)));
                }
                return;
            }
            Message::Settle(id, result) => self.host.ready.borrow_mut().push_back((id, result)),
            Message::Shutdown => {}
        }
        self.enter(|_| Ok(()));
    }

    /// Run `entry` in the guest, then deliver settled requests and run the
    /// guest's jobs until both are exhausted, all within one deadline. An
    /// uncaught error, an interrupt or an exhausted limit fails the worker.
    fn enter(&self, entry: impl FnOnce(&Ctx<'_>) -> rquickjs::Result<()>) {
        self.clock.deadline.set(Some(Instant::now() + DEADLINE));
        let result = self
            .context
            .with(|ctx| entry(&ctx).map_err(|e| describe(&ctx, e)));
        if let Err(message) = result {
            self.uncaught(message);
        }
        loop {
            if self.host.shared.terminated().is_cancelled() {
                break;
            }
            let ready = self.host.ready.borrow_mut().pop_front();
            if let Some((id, result)) = ready {
                let host = self.host.clone();
                let settled = self
                    .context
                    .with(|ctx| host.settle(&ctx, id, result).map_err(|e| describe(&ctx, e)));
                if let Err(message) = settled {
                    self.uncaught(message);
                }
                continue;
            }
            match self.runtime.execute_pending_job() {
                Ok(true) => {}
                Ok(false) => break,
                Err(job) => {
                    let message = job.0.with(|ctx| describe(&ctx, rquickjs::Error::Exception));
                    self.uncaught(message);
                }
            }
        }
        self.clock.deadline.set(None);
        if self.clock.expired.get() {
            self.uncaught(String::new());
        }
    }

    fn uncaught(&self, message: String) {
        let error = if self.clock.expired.get() {
            Error::new(
                ErrorCode::Timeout,
                format!(
                    "the worker ran for {} s without yielding",
                    DEADLINE.as_secs()
                ),
            )
        } else {
            Error::new(ErrorCode::InternalError, format!("worker error: {message}"))
        };
        self.host.shared.fail(error);
    }
}

/// Describe a failed entry into the guest, taking its pending exception.
fn describe(ctx: &Ctx<'_>, error: rquickjs::Error) -> String {
    if !matches!(error, rquickjs::Error::Exception) {
        return error.to_string();
    }
    let thrown = ctx.catch();
    if let Some(object) = thrown.as_object() {
        let name: String = object.get("name").unwrap_or_else(|_| "Error".to_owned());
        let message: String = object.get("message").unwrap_or_default();
        return format!("{name}: {message}");
    }
    thrown
        .as_string()
        .and_then(|s| s.to_string().ok())
        .unwrap_or_else(|| "a non-error value was thrown".to_owned())
}

/// Hands the bridge's bytes to the host as strings of one character per
/// byte, which the host reads without touching guest memory, and installs
/// `__host_send` and `__host_request` over the raw functions.
const BRIDGE: &str = r#"
(function (send, request) {
  "use strict";
  const U8 = Uint8Array;
  const fromCharCode = String.fromCharCode;
  const apply = Reflect.apply;
  const latin1 = (buffer) => {
    if (buffer === null || buffer === undefined) return null;
    const bytes = new U8(buffer);
    let text = "";
    for (let i = 0; i < bytes.length; i += 8192) {
      text += apply(fromCharCode, null, bytes.subarray(i, i + 8192));
    }
    return text;
  };
  globalThis.__host_send = (method, args, bytes) => send(method, args, latin1(bytes));
  globalThis.__host_request = (method, args, bytes) => request(method, args, latin1(bytes));
})(globalThis.__host_send_raw, globalThis.__host_request_raw);
delete globalThis.__host_send_raw;
delete globalThis.__host_request_raw;
"#;

/// Install the host functions and the capabilities the prelude reads.
fn install<'js>(ctx: &Ctx<'js>, host: &Rc<Host>, config: Option<&Value>) -> rquickjs::Result<()> {
    let globals = ctx.globals();
    let h = host.clone();
    globals.set(
        "__host_send_raw",
        Function::new(
            ctx.clone(),
            move |method: String, args: String, bytes: Opt<Option<String>>| {
                h.event(&method, parse(&args), bytes.0.flatten().map(latin1));
            },
        )?,
    )?;
    let h = host.clone();
    globals.set(
        "__host_request_raw",
        Function::new(
            ctx.clone(),
            move |ctx: Ctx<'js>,
                  method: String,
                  args: String,
                  bytes: Opt<Option<String>>|
                  -> rquickjs::Result<Promise<'js>> {
                let (promise, resolve, reject) = ctx.promise()?;
                let id = {
                    let mut state = h.state.borrow_mut();
                    state.next_id += 1;
                    let id = state.next_id;
                    state.pending.insert(
                        id,
                        (
                            Persistent::save(&ctx, resolve),
                            Persistent::save(&ctx, reject),
                        ),
                    );
                    id
                };
                h.request(id, &method, parse(&args), bytes.0.flatten().map(latin1));
                Ok(promise)
            },
        )?,
    )?;
    ctx.eval::<(), _>(BRIDGE)?;
    globals.set(
        "__host_random",
        Function::new(
            ctx.clone(),
            |ctx: Ctx<'js>, n: f64| -> rquickjs::Result<ArrayBuffer<'js>> {
                let mut bytes = vec![0; n.clamp(0.0, 65536.0) as usize];
                getrandom::fill(&mut bytes)
                    .map_err(|_| Exception::throw_internal(&ctx, "no entropy available"))?;
                ArrayBuffer::new(ctx, bytes)
            },
        )?,
    )?;
    globals.set(
        "__host_url",
        Function::new(ctx.clone(), |input: String, base: Opt<Option<String>>| {
            parse_url(&input, base.0.flatten().as_deref())
        })?,
    )?;
    let capabilities = Object::new(ctx.clone())?;
    capabilities.set("fetch", true)?;
    if let Some(config) = config {
        capabilities.set("config", to_js(ctx, config)?)?;
    }
    globals.set("__host_capabilities", capabilities)?;
    Ok(())
}

fn parse(args: &str) -> Json {
    serde_json::from_str(args).unwrap_or(Json::Null)
}

/// The bytes a bridge string carries, one per character.
fn latin1(text: String) -> Bytes {
    text.chars().map(|c| c as u8).collect()
}

/// A WHATWG URL's parts as the prelude's `URL` reads them, or `None` when
/// `input` does not parse.
fn parse_url(input: &str, base: Option<&str>) -> Option<String> {
    let url = match base {
        Some(base) => url::Url::parse(base).ok()?.join(input).ok()?,
        None => url::Url::parse(input).ok()?,
    };
    let host = url.host_str().unwrap_or_default();
    let port = url.port().map(|p| p.to_string()).unwrap_or_default();
    let query = url.query().map(|q| format!("?{q}")).unwrap_or_default();
    let fragment = url.fragment().map(|f| format!("#{f}")).unwrap_or_default();
    Some(
        json!({
            "href": url.as_str(),
            "protocol": format!("{}:", url.scheme()),
            "username": url.username(),
            "password": url.password().unwrap_or_default(),
            "host": if port.is_empty() { host.to_owned() } else { format!("{host}:{port}") },
            "hostname": host,
            "port": port,
            "pathname": url.path(),
            "search": if query == "?" { String::new() } else { query },
            "hash": if fragment == "#" { String::new() } else { fragment },
            "origin": url.origin().ascii_serialization(),
        })
        .to_string(),
    )
}

/// `value` as the guest receives it.
fn to_js<'js>(ctx: &Ctx<'js>, value: &Value) -> rquickjs::Result<rquickjs::Value<'js>> {
    use rquickjs::IntoJs as _;
    match value {
        Value::Null => Ok(rquickjs::Value::new_null(ctx.clone())),
        Value::Bool(b) => b.into_js(ctx),
        Value::Number(n) => n.into_js(ctx),
        Value::String(s) => s.as_str().into_js(ctx),
        Value::Bytes(bytes) => Ok(TypedArray::<u8>::new(ctx.clone(), bytes.clone())?.into_value()),
        Value::Array(items) => {
            let array = Array::new(ctx.clone())?;
            for (i, item) in items.iter().enumerate() {
                array.set(i, to_js(ctx, item)?)?;
            }
            Ok(array.into_value())
        }
        Value::Map(entries) => {
            let object = Object::new(ctx.clone())?;
            // Defined, not assigned, as structured clone does, so a
            // `__proto__` entry is an own property and not the prototype.
            for (key, item) in entries {
                let item = rquickjs::object::Property::from(to_js(ctx, item)?)
                    .writable()
                    .enumerable()
                    .configurable();
                object.prop(key.as_str(), item)?;
            }
            Ok(object.into_value())
        }
    }
}

/// A logged value, as the prelude encodes it: JSON scalars and arrays as
/// themselves, and tagged objects for `undefined`, non-finite numbers, bytes
/// (a range of the event's bytes) and objects.
fn log_arg(value: &Json, bytes: &[u8]) -> LogArg {
    match value {
        Json::String(s) => LogArg::String(s.clone()),
        Json::Number(n) => LogArg::Number(n.as_f64().unwrap_or(f64::NAN)),
        Json::Bool(b) => LogArg::Bool(*b),
        Json::Null => LogArg::Null,
        Json::Array(items) => LogArg::Array(items.iter().map(|i| log_arg(i, bytes)).collect()),
        Json::Object(tagged) => match tagged.iter().next() {
            Some((tag, _)) if tag == "undefined" => LogArg::Undefined,
            Some((tag, Json::String(n))) if tag == "number" => {
                LogArg::Number(n.parse().unwrap_or(f64::NAN))
            }
            Some((tag, Json::Array(range))) if tag == "bytes" => {
                let at = |i: usize| range.get(i).and_then(Json::as_u64).unwrap_or(0) as usize;
                let (start, len) = (at(0), at(1));
                LogArg::Bytes(
                    start
                        .checked_add(len)
                        .and_then(|end| bytes.get(start..end))
                        .unwrap_or_default()
                        .to_vec(),
                )
            }
            Some((tag, Json::Array(entries))) if tag == "object" => LogArg::Object(
                entries
                    .iter()
                    .filter_map(|entry| {
                        let key = entry.get(0)?.as_str()?.to_owned();
                        Some((key, log_arg(entry.get(1)?, bytes)))
                    })
                    .collect(),
            ),
            _ => LogArg::String(value.to_string()),
        },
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

fn aborted() -> Error {
    Error::new(ErrorCode::Cancelled, "The operation was aborted.")
}

fn unknown(what: &str) -> Error {
    Error::new(ErrorCode::Closed, format!("no such {what}"))
}

fn id(args: &Json, key: &str) -> u64 {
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

fn redirect_of(name: &str) -> Option<Redirect> {
    match name {
        "follow" => Some(Redirect::Follow),
        "manual" => Some(Redirect::Manual),
        "error" => Some(Redirect::Error),
        _ => None,
    }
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
            self.state.borrow_mut().aborts.insert(seq, token.clone());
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
        let Some((resolve, reject)) = self.state.borrow_mut().pending.remove(&id) else {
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

    /// Hand `call` to the first waiting `acceptCall`, or queue it.
    fn offer(&self, call: Call) {
        if call.respond.is_closed() {
            return;
        }
        let accept = self.state.borrow_mut().accepts.pop_front();
        match accept {
            Some((promise, _)) => self.deliver(promise, call),
            None => self.state.borrow_mut().calls.push_back(call),
        }
    }

    fn deliver(&self, promise: u64, call: Call) {
        let mut init = json!({
            "method": call.method,
            "headers": call.headers.iter().map(|(k, v)| json!([k, v])).collect::<Vec<_>>(),
        });
        if let Some(redirect) = call.redirect {
            init["redirect"] = json!(match redirect {
                Redirect::Follow => "follow",
                Redirect::Manual => "manual",
                Redirect::Error => "error",
            });
        }
        let mut value =
            json!({"id": call.id, "kind": "fetch", "url": call.url, "requestInit": init});
        let (bytes, request_body) = match call.body.map(Body::into_full) {
            None => (None, None),
            Some(Ok(bytes)) => (Some(bytes), None),
            Some(Err(body)) => {
                value["body"] = json!("stream");
                (None, Some(Arc::new(tokio::sync::Mutex::new(body))))
            }
        };
        self.state.borrow_mut().in_flight.insert(
            call.id,
            InFlight {
                url: call.url,
                respond: Some(call.respond),
                request_body,
                writer: None,
            },
        );
        self.settle_soon(
            promise,
            Ok(Reply {
                value: Some(value),
                bytes,
                keep: None,
            }),
        );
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
                let timer = self.state.borrow_mut().timers.remove(&id(&args, "id"));
                if let Some((promise, task)) = timer {
                    task.abort();
                    self.state.borrow_mut().pending.remove(&promise);
                }
            }
            "call.accept.abort" => {
                let seq = args.get("seq").and_then(Json::as_u64);
                let mut state = self.state.borrow_mut();
                if let Some(index) = state.accepts.iter().position(|(_, s)| *s == seq) {
                    let (promise, _) = state.accepts.remove(index).expect("found above");
                    drop(state);
                    self.settle_soon(promise, Err(aborted()));
                }
            }
            "call.respond" => self.respond(&args, bytes),
            "call.end" => {
                let call = self.state.borrow_mut().in_flight.remove(&id(&args, "id"));
                if let Some(writer) = call.and_then(|call| call.writer) {
                    writer.finish();
                }
            }
            "call.fail" => {
                let Some(call) = self.state.borrow_mut().in_flight.remove(&id(&args, "id")) else {
                    return;
                };
                let error = &args["error"];
                let error = Error::worker(
                    error.get("code").and_then(Json::as_str),
                    error
                        .get("message")
                        .and_then(Json::as_str)
                        .unwrap_or("the worker failed the call"),
                );
                if let Some(respond) = call.respond {
                    let _ = respond.send(Err(error));
                } else if let Some(writer) = call.writer {
                    writer.fail(error);
                }
            }
            "fetch.end" => {
                let upload = self
                    .state
                    .borrow_mut()
                    .fetches
                    .get_mut(&id(&args, "id"))
                    .and_then(|fetch| fetch.upload.take());
                if let Some(upload) = upload {
                    upload.finish();
                }
            }
            "fetch.abort" | "fetch.cancel" => {
                let fetch = self.state.borrow_mut().fetches.remove(&id(&args, "id"));
                if let Some(fetch) = fetch {
                    fetch.cancel.cancel();
                    if let Some(upload) = fetch.upload {
                        upload.fail(aborted());
                    }
                }
            }
            "kps.abort" => {
                let token = self.state.borrow_mut().aborts.remove(&id(&args, "seq"));
                if let Some(token) = token {
                    token.cancel();
                }
            }
            _ => {}
        }
    }

    fn log(&self, args: &Json, bytes: &[u8]) {
        let level = match args.get("level").and_then(Json::as_str) {
            Some("debug") => LogLevel::Debug,
            Some("warn") => LogLevel::Warn,
            Some("error") => LogLevel::Error,
            _ => LogLevel::Info,
        };
        let args = args
            .get("args")
            .and_then(Json::as_array)
            .into_iter()
            .flatten()
            .map(|arg| log_arg(arg, bytes))
            .collect();
        self.shared.logs.push(LogEntry { level, args });
    }

    /// Answer a call's fetch with the head the guest responded with.
    fn respond(&self, args: &Json, bytes: Option<Bytes>) {
        let call = id(args, "id");
        let mut state = self.state.borrow_mut();
        let Some(entry) = state.in_flight.get_mut(&call) else {
            return;
        };
        let Some(respond) = entry.respond.take() else {
            return;
        };
        let head = response_head(args, &entry.url);
        let streams = args.get("body").and_then(Json::as_str) == Some("stream");
        let response = head.map(|mut response| {
            if streams {
                let (writer, body, gone) = pipe::pipe(self.shared.termination());
                entry.writer = Some(writer);
                *response.body_mut() = body;
                // A dropped response body aborts the call.
                let sender = self.sender.clone();
                self.runtime.spawn(async move {
                    let _ = gone.await;
                    let _ = sender.send(Message::CallDropped(call));
                });
            } else {
                *response.body_mut() = Body::from(bytes.unwrap_or_default());
            }
            response
        });
        if !streams || response.is_err() {
            state.in_flight.remove(&call);
        }
        drop(state);
        let _ = respond.send(response);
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
            "call.accept" => {
                let seq = args.get("seq").and_then(Json::as_u64);
                let call = {
                    let mut state = self.state.borrow_mut();
                    loop {
                        match state.calls.pop_front() {
                            Some(call) if call.respond.is_closed() => {}
                            next => break next,
                        }
                    }
                };
                match call {
                    Some(call) => self.deliver(id, call),
                    None => self.state.borrow_mut().accepts.push_back((id, seq)),
                }
            }
            "call.read" => {
                let body = self
                    .state
                    .borrow()
                    .in_flight
                    .get(&args_id(&args))
                    .and_then(|call| call.request_body.clone());
                match body {
                    Some(body) => drop(self.spawn(id, read_body(body))),
                    None => self.settle_soon(id, Ok(Reply::done())),
                }
            }
            "call.write" => {
                let call = args_id(&args);
                let writer = self
                    .state
                    .borrow()
                    .in_flight
                    .get(&call)
                    .and_then(|entry| entry.writer.clone());
                let Some(writer) = writer else {
                    return self.settle_soon(id, Err(unknown("call body")));
                };
                let sender = self.sender.clone();
                self.spawn(id, async move {
                    let written = writer.write(bytes.unwrap_or_default()).await;
                    if written.is_err() {
                        let _ = sender.send(Message::CallDropped(call));
                    }
                    written.map(|()| Reply::default())
                });
            }
            "fetch" => self.fetch(id, &args, bytes),
            "fetch.write" => {
                let upload = self
                    .state
                    .borrow()
                    .fetches
                    .get(&args_id(&args))
                    .and_then(|fetch| fetch.upload.clone());
                match upload {
                    Some(upload) => drop(self.spawn(id, async move {
                        upload.write(bytes.unwrap_or_default()).await?;
                        Ok(Reply::default())
                    })),
                    None => self.settle_soon(id, Err(unknown("fetch upload"))),
                }
            }
            "fetch.read" => {
                let fetch = self
                    .state
                    .borrow()
                    .fetches
                    .get(&args_id(&args))
                    .and_then(|fetch| Some((fetch.body.clone()?, fetch.cancel.clone())));
                match fetch {
                    Some((body, cancel)) => drop(self.spawn(id, async move {
                        tokio::select! {
                            () = cancel.cancelled() => Err(aborted()),
                            read = read_body(body) => read,
                        }
                    })),
                    None => self.settle_soon(id, Err(unknown("fetch body"))),
                }
            }
            method if method.starts_with("kps.") => self.kps(id, method, &args, bytes),
            method if method.starts_with("storage.") => self.storage(id, method, &args, bytes),
            _ => self.settle_soon(
                id,
                Err(Error::new(
                    ErrorCode::Unsupported,
                    format!("no such capability: {method}"),
                )),
            ),
        }
    }

    /// The guest's `fetch`, over the plain network under the address policy.
    fn fetch(&self, id: u64, args: &Json, bytes: Option<Bytes>) {
        let fetch = args_id(args);
        let request = guest_request(args, bytes);
        let mut entry = GuestFetch::default();
        let request = request.map(|mut request| {
            if args.get("body").and_then(Json::as_str) == Some("stream") {
                let (writer, body, _) = pipe::pipe(self.shared.termination());
                entry.upload = Some(writer);
                *request.body_mut() = body;
            }
            request
        });
        let request = match request {
            Ok(request) => request,
            Err(error) => return self.settle_soon(id, Err(error)),
        };
        let cancel = entry.cancel.clone();
        self.state.borrow_mut().fetches.insert(fetch, entry);
        let network = self.network.clone();
        self.spawn(id, async move {
            let response = tokio::select! {
                () = cancel.cancelled() => return Err(aborted()),
                response = network.fetch(request) => response?,
            };
            let url = response
                .extensions()
                .get::<ResponseUrl>()
                .map(|url| url.0.to_string())
                .unwrap_or_default();
            let headers: Vec<Json> = response
                .headers()
                .iter()
                .map(|(name, value)| {
                    json!([name.as_str(), String::from_utf8_lossy(value.as_bytes())])
                })
                .collect();
            let status = response.status();
            Ok(Reply {
                value: Some(json!({
                    "status": status.as_u16(),
                    "statusText": status.canonical_reason().unwrap_or_default(),
                    "headers": headers,
                    "url": url,
                    "body": "stream",
                })),
                bytes: None,
                keep: Some(Keep::FetchBody(fetch, response.into_body())),
            })
        });
    }

    fn kps(&self, id: u64, method: &str, args: &Json, bytes: Option<Bytes>) {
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
                let operation: std::pin::Pin<
                    Box<dyn Future<Output = Result<Reply, Error>> + Send>,
                > = match method {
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
                    _ => {
                        return self.settle_soon(
                            id,
                            Err(Error::new(
                                ErrorCode::Unsupported,
                                format!("no such capability: {method}"),
                            )),
                        );
                    }
                };
                self.spawn(id, operation);
            }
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
                _ => {
                    return self.settle_soon(
                        id,
                        Err(Error::new(
                            ErrorCode::Unsupported,
                            format!("no such capability: {method}"),
                        )),
                    );
                }
            };
        self.spawn(id, operation);
    }
}

fn args_id(args: &Json) -> u64 {
    id(args, "id")
}

fn id_of(args: &Json, key: &str) -> u64 {
    id(args, key)
}

/// The response head a guest answered a call with.
fn response_head(args: &Json, request_url: &str) -> Result<Response<Body>, Error> {
    let invalid = |what: &str| {
        Error::new(
            ErrorCode::ProtocolError,
            format!("the worker responded with an invalid {what}"),
        )
    };
    let status = args.get("status").and_then(Json::as_u64).unwrap_or(200);
    let status = u16::try_from(status)
        .ok()
        .and_then(|status| StatusCode::from_u16(status).ok())
        .ok_or_else(|| invalid("status"))?;
    let mut response = Response::new(Body::empty());
    *response.status_mut() = status;
    for (name, value) in header_list(&args["headers"]) {
        let name = HeaderName::try_from(name).map_err(|_| invalid("header"))?;
        let value = HeaderValue::try_from(value).map_err(|_| invalid("header"))?;
        response.headers_mut().append(name, value);
    }
    let url = args
        .get("url")
        .and_then(Json::as_str)
        .filter(|url| !url.is_empty())
        .unwrap_or(request_url);
    if let Ok(url) = url.parse::<Uri>() {
        response.extensions_mut().insert(ResponseUrl(url));
    }
    Ok(response)
}

/// The request a guest's `fetch` describes.
fn guest_request(args: &Json, bytes: Option<Bytes>) -> Result<Request<Body>, Error> {
    let invalid = |what: &str| Error::new(ErrorCode::Unsupported, format!("fetch: invalid {what}"));
    let method =
        Method::from_bytes(text(args, "method").as_bytes()).map_err(|_| invalid("method"))?;
    let uri: Uri = text(args, "url").parse().map_err(|_| invalid("URL"))?;
    let mut request = Request::new(Body::from(bytes.unwrap_or_default()));
    *request.method_mut() = method;
    *request.uri_mut() = uri;
    for (name, value) in header_list(&args["headers"]) {
        let name = HeaderName::try_from(name).map_err(|_| invalid("header"))?;
        let value = HeaderValue::try_from(value).map_err(|_| invalid("header"))?;
        request.headers_mut().append(name, value);
    }
    if let Some(redirect) = args
        .get("redirect")
        .and_then(Json::as_str)
        .and_then(redirect_of)
    {
        request.extensions_mut().insert(redirect);
    }
    Ok(request)
}
