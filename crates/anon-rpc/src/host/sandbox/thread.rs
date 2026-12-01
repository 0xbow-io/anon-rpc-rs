//! The guest thread: a QuickJS runtime under a heap, stack and time budget,
//! which installs the platform, evaluates the bundle, then serves the host's
//! messages until the worker ends.

use std::{
    cell::{Cell, RefCell},
    panic::AssertUnwindSafe,
    rc::Rc,
    sync::Arc,
    time::{Duration, Instant},
};

use rquickjs::{Context, Ctx, Function, Persistent, Runtime};
use tokio::{runtime::Handle, sync::mpsc};

use super::{Host, Message, bridge};
use crate::{
    AnonRpcWorker, Error, ErrorCode,
    host::{Settings, Value, storage::Storage},
    worker::Shared,
};

/// The guest's platform: one script, kept in parts by concern under
/// `prelude/` and evaluated as the parts joined in order.
const PRELUDE: &str = concat!(
    include_str!("prelude/00-bridge.js"),
    include_str!("prelude/05-plain.g.js"),
    include_str!("prelude/10-text.js"),
    include_str!("prelude/20-abort-timers.js"),
    include_str!("prelude/30-streams.js"),
    include_str!("prelude/40-fetch-types.js"),
    include_str!("prelude/50-crypto-console.js"),
    include_str!("prelude/60-capabilities.js"),
    include_str!("prelude/70-install.js"),
);

/// The guest's heap.
const HEAP_BYTES: usize = 64 * 1024 * 1024;
/// How long guest code can run in one entry before it is interrupted.
const DEADLINE: Duration = Duration::from_secs(5);
/// QuickJS's stack budget, within the thread's stack, so that runaway
/// recursion is a guest exception.
const STACK_BYTES: usize = 1024 * 1024;
const THREAD_STACK_BYTES: usize = 8 * 1024 * 1024;

/// The deadline of the current guest entry.
#[derive(Default)]
struct Clock {
    deadline: Cell<Option<Instant>>,
    expired: Cell<bool>,
}

/// Run `bundle` in a new sandbox on a dedicated thread.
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
    context: Context,
    clock: Rc<Clock>,
    host: Rc<Host>,
}

impl Sandbox {
    /// Install the platform, then evaluate the hash-checked bundle.
    fn boot(&self, bundle: &[u8], config: Option<Value>) {
        let host = self.host.clone();
        self.enter(|ctx| {
            bridge::install(ctx, &host, config.as_ref())?;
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
            let drained = self.context.with(|ctx| {
                ctx.drain_jobs()
                    .map_err(|job| job.into_value(&ctx).map_or_else(|e| e.to_string(), thrown))
            });
            match drained {
                Ok(()) if self.host.ready.borrow().is_empty() => break,
                Ok(()) => {}
                Err(message) => self.uncaught(message),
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
    thrown(ctx.catch())
}

/// Describe a value the guest threw.
fn thrown(thrown: rquickjs::Value<'_>) -> String {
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
