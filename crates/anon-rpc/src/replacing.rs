use std::{
    collections::{BTreeMap, BTreeSet},
    future::{Future, poll_fn},
    pin::pin,
    sync::Arc,
    task::Poll,
    time::Duration,
};

use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, Net};

use crate::{
    AnonRpcWorker, Error, ErrorCode, Request, Response, Value, error::TOR_EXIT_FAILURE_KINDS,
    host::HostLoop, tor::offer,
};

pub(crate) const REPLACING_MAILBOX_MAX: u32 = 64;
pub(crate) const CALLS_MAX: u32 = 4096;
pub(crate) const WAITERS_MAX: usize = 4096;
pub(crate) const HOSTS_MAX: usize = 4096;

#[derive(Clone, Debug, Default)]
#[non_exhaustive]
pub struct ReplacingOptions {
    pub call_timeout: Option<Duration>,
    pub ready_timeout: Option<Duration>,
}

pub(crate) trait Starter: Send + Sync + 'static {
    fn start(&self) -> BoxFuture<Result<AnonRpcWorker, Error>>;

    fn retired(&self, worker: AnonRpcWorker);
}

struct Fresh<F>(F);

impl<F: Fn() -> AnonRpcWorker + Send + Sync + 'static> Starter for Fresh<F> {
    fn start(&self) -> BoxFuture<Result<AnonRpcWorker, Error>> {
        let worker = (self.0)();
        Box::pin(async move { Ok(worker) })
    }

    fn retired(&self, worker: AnonRpcWorker) {
        worker.close();
    }
}

struct Joining<F> {
    start: F,
    net: Arc<dyn Net>,
}

impl<F: Fn(&Arc<dyn Net>) -> AnonRpcWorker + Send + Sync + 'static> Starter for Joining<F> {
    fn start(&self) -> BoxFuture<Result<AnonRpcWorker, Error>> {
        let worker = (self.start)(&self.net);
        Box::pin(async move { Ok(worker) })
    }

    fn retired(&self, worker: AnonRpcWorker) {
        worker.close();
    }
}

fn replacing_loop(name: &str) -> Option<Arc<dyn Net>> {
    let config = poll_loop::RuntimeConfig {
        name: name.to_owned(),
        storage_dir: None,
    };
    let runtime = poll_loop::Runtime::start(config).ok()?;
    Some(Arc::new(runtime))
}

impl AnonRpcWorker {
    pub fn replacing<F>(start: F, options: ReplacingOptions) -> AnonRpcWorker
    where
        F: Fn() -> AnonRpcWorker + Send + Sync + 'static,
    {
        let Some(net) = replacing_loop("anon-rpc-replacing") else {
            return AnonRpcWorker::with_replacing(Replacing::failed());
        };
        AnonRpcWorker::with_replacing(Replacing::new(Arc::new(Fresh(start)), options, net))
    }

    #[doc(hidden)]
    pub fn replacing_on_loop<F>(start: F, options: ReplacingOptions) -> AnonRpcWorker
    where
        F: Fn(&Arc<dyn Net>) -> AnonRpcWorker + Send + Sync + 'static,
    {
        let Some(net) = replacing_loop("anon-rpc-network") else {
            return AnonRpcWorker::with_replacing(Replacing::failed());
        };
        let starter = Joining {
            start,
            net: net.clone(),
        };
        AnonRpcWorker::with_replacing(Replacing::new(Arc::new(starter), options, net))
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub fn replacing_for_tests<F>(
        start: F,
        options: ReplacingOptions,
        net: Arc<dyn Net>,
    ) -> AnonRpcWorker
    where
        F: Fn() -> AnonRpcWorker + Send + Sync + 'static,
    {
        AnonRpcWorker::with_replacing(Replacing::new(Arc::new(Fresh(start)), options, net))
    }
}

#[derive(Clone)]
pub(crate) struct Replacing {
    mailbox: mpsc::Sender<Command>,
    settles: mpsc::Sender<Settle>,
    net: Option<Arc<dyn Net>>,
    host: Option<HostLoop>,
    options: ReplacingOptions,
}

enum Command {
    Acquire {
        host: Option<String>,
        reply: oneshot::Sender<Result<Acquired, Error>>,
    },
    Retire(u64),
    Close,
}

struct Acquired {
    slot: u64,
    worker: AnonRpcWorker,
    answers_at_send: u64,
}

struct Settle {
    slot: u64,
    host: Option<String>,
    outcome: Outcome,
    answers_at_send: u64,
}

impl Replacing {
    pub(crate) fn new(
        starter: Arc<dyn Starter>,
        options: ReplacingOptions,
        net: Arc<dyn Net>,
    ) -> Replacing {
        let (mailbox, commands) = mpsc::channel(REPLACING_MAILBOX_MAX);
        let (settles, settled) = mpsc::channel(CALLS_MAX);
        let (outcomes, start_queue) = mpsc::channel(REPLACING_MAILBOX_MAX);
        let actor = Supervisor {
            starter,
            ready_timeout: options.ready_timeout,
            net: net.clone(),
            outcomes,
            current: None,
            next_slot: 0,
            closed: false,
        };
        if net
            .spawn(Box::pin(actor.run(commands, settled, start_queue)))
            .is_err()
        {
            return Replacing::failed();
        }
        Replacing {
            mailbox,
            settles,
            host: Some(HostLoop::new(net.clone())),
            net: Some(net),
            options,
        }
    }

    fn failed() -> Replacing {
        let (mailbox, _) = mpsc::channel(1);
        let (settles, _) = mpsc::channel(1);
        Replacing {
            mailbox,
            settles,
            net: None,
            host: None,
            options: ReplacingOptions::default(),
        }
    }

    pub(crate) fn host_loop(&self) -> Option<HostLoop> {
        self.host.clone()
    }

    async fn acquire(&self, host: Option<String>) -> Result<Acquired, Error> {
        let (reply, answer) = oneshot::channel();
        self.mailbox
            .clone()
            .send(Command::Acquire { host, reply })
            .await
            .map_err(|_| Error::closed())?;
        answer.await.map_err(|_| Error::closed())?
    }

    pub(crate) async fn ready(&self) -> Result<(), Error> {
        let acquired = self.acquire(None).await?;
        self.settle(&acquired, None, Outcome::Abandoned);
        Ok(())
    }

    pub(crate) async fn fetch(&self, request: Request) -> Result<Response, Error> {
        let keyed = is_keyed(&request);
        let host = (!keyed || sim_canary!("replacing-counts-keyed-calls")).then(|| {
            if sim_canary!("replacing-one-host-for-all") {
                String::new()
            } else {
                host_of(&request.url)
            }
        });
        let acquired = self.acquire(host.clone()).await?;
        let mut call = Call {
            replacing: self,
            acquired: &acquired,
            host,
            settled: false,
        };
        acquired.worker.check(&request)?;
        let Some(net) = &self.net else {
            return Err(Error::closed());
        };
        let deadline_ms = self.options.call_timeout.map(|timeout| {
            net.now_ms()
                .saturating_add(u64::try_from(timeout.as_millis()).unwrap_or(u64::MAX))
        });
        match head_or(
            acquired.worker.fetching(request),
            deadline_ms.map(|at| net.sleep_until_ms(at)),
        )
        .await
        {
            Some(Ok(response)) => {
                call.settle(Outcome::Answered);
                Ok(match deadline_ms {
                    Some(at) if !sim_canary!("replacing-body-outlives-deadline") => {
                        response.map_body(|body| body.until(net.sleep_until_ms(at)))
                    }
                    _ => response,
                })
            }
            Some(Err(error)) => {
                call.settle(Outcome::Failed);
                if acquired.worker.has_ended().await
                    && !sim_canary!("replacing-keeps-a-failed-worker")
                {
                    let _ = self
                        .mailbox
                        .clone()
                        .send(Command::Retire(acquired.slot))
                        .await;
                }
                Err(error)
            }
            None => {
                call.settle(Outcome::Timeout);
                Err(Error::new(
                    ErrorCode::Timeout,
                    "the worker did not answer in time",
                ))
            }
        }
    }

    fn settle(&self, acquired: &Acquired, host: Option<String>, outcome: Outcome) {
        offer(
            &self.settles,
            Settle {
                slot: acquired.slot,
                host,
                outcome,
                answers_at_send: acquired.answers_at_send,
            },
        );
    }

    pub(crate) fn close(&self) {
        offer(&self.mailbox, Command::Close);
    }
}

struct Call<'c> {
    replacing: &'c Replacing,
    acquired: &'c Acquired,
    host: Option<String>,
    settled: bool,
}

impl Call<'_> {
    fn settle(&mut self, outcome: Outcome) {
        self.settled = true;
        self.replacing
            .settle(self.acquired, self.host.take(), outcome);
    }
}

impl Drop for Call<'_> {
    fn drop(&mut self) {
        if !self.settled {
            if sim_canary!("replacing-counts-abandoned-calls") {
                self.settle(Outcome::Failed);
            } else {
                self.settle(Outcome::Abandoned);
            }
        }
    }
}

type Waiter = (Option<String>, oneshot::Sender<Result<Acquired, Error>>);

struct Slot {
    id: u64,
    worker: Option<AnonRpcWorker>,
    started: Option<Result<AnonRpcWorker, Error>>,
    waiters: Vec<Waiter>,
    health: RouteHealth,
    stop: Option<oneshot::Sender<Error>>,
}

struct Supervisor {
    starter: Arc<dyn Starter>,
    ready_timeout: Option<Duration>,
    net: Arc<dyn Net>,
    outcomes: mpsc::Sender<(u64, Result<AnonRpcWorker, Error>)>,
    current: Option<Slot>,
    next_slot: u64,
    closed: bool,
}

enum Event {
    Command(Command),
    Settle(Settle),
    Started(u64, Result<AnonRpcWorker, Error>),
    Gone,
}

impl Supervisor {
    async fn run(
        mut self,
        mut commands: mpsc::Receiver<Command>,
        mut settles: mpsc::Receiver<Settle>,
        mut starts: mpsc::Receiver<(u64, Result<AnonRpcWorker, Error>)>,
    ) {
        // Bound: each turn handles one message, and the loop ends when every handle is gone.
        loop {
            let event = poll_fn(|cx| {
                if let Poll::Ready(Some(settle)) = settles.poll_recv(cx) {
                    return Poll::Ready(Event::Settle(settle));
                }
                if let Poll::Ready(Some((id, outcome))) = starts.poll_recv(cx) {
                    return Poll::Ready(Event::Started(id, outcome));
                }
                commands
                    .poll_recv(cx)
                    .map(|command| command.map_or(Event::Gone, Event::Command))
            })
            .await;
            match event {
                Event::Command(command) => self.command(command),
                Event::Settle(settle) => self.settled(settle),
                Event::Started(id, outcome) => self.started(id, outcome),
                Event::Gone => break,
            }
        }
        self.retire_current();
    }

    fn command(&mut self, command: Command) {
        match command {
            Command::Acquire { host, reply } => self.acquire(host, reply),
            Command::Retire(id) => {
                if self.current.as_ref().is_some_and(|slot| slot.id == id) {
                    self.retire_current();
                }
            }
            Command::Close => {
                self.closed = true;
                if sim_canary!("replacing-close-keeps-the-worker") {
                    self.current = None;
                } else {
                    self.retire_current();
                }
            }
        }
    }

    fn acquire(&mut self, host: Option<String>, reply: oneshot::Sender<Result<Acquired, Error>>) {
        if self.closed {
            let _ = reply.send(Err(Error::closed()));
            return;
        }
        if self.current.is_none() {
            self.start();
        }
        let Some(slot) = self.current.as_mut() else {
            let _ = reply.send(Err(Error::closed()));
            return;
        };
        match &slot.started {
            None if slot.waiters.len() < WAITERS_MAX => slot.waiters.push((host, reply)),
            None => {
                let _ = reply.send(Err(Error::new(
                    ErrorCode::QueueFull,
                    "too many calls are waiting",
                )));
            }
            Some(Ok(worker)) => {
                let acquired = slot.acquired(worker.clone(), host.as_deref());
                let _ = reply.send(Ok(acquired));
            }
            Some(Err(error)) => {
                let _ = reply.send(Err(error.clone()));
            }
        }
    }

    fn start(&mut self) {
        let id = self.next_slot;
        self.next_slot += 1;
        let (stop, stopped) = oneshot::channel();
        self.current = Some(Slot {
            id,
            worker: None,
            started: None,
            waiters: Vec::new(),
            health: RouteHealth::default(),
            stop: Some(stop),
        });
        let starting = starting(
            self.starter.clone(),
            self.net.clone(),
            self.ready_timeout,
            id,
            self.outcomes.clone(),
            stopped,
        );
        if self.net.spawn(Box::pin(starting)).is_err() {
            self.started(id, Err(Error::closed()));
        }
    }

    fn started(&mut self, id: u64, outcome: Result<AnonRpcWorker, Error>) {
        let Some(slot) = self.current.as_mut().filter(|slot| slot.id == id) else {
            if let Ok(worker) = outcome {
                self.starter.retired(worker);
            }
            return;
        };
        if let Ok(worker) = &outcome {
            slot.worker = Some(worker.clone());
        }
        let waiters = std::mem::take(&mut slot.waiters);
        for (host, reply) in waiters {
            let answer = match &outcome {
                Ok(worker) => Ok(slot.acquired(worker.clone(), host.as_deref())),
                Err(_) if sim_canary!("replacing-start-error-lost") => Err(Error::closed()),
                Err(error) => Err(error.clone()),
            };
            let _ = reply.send(answer);
        }
        let failed = outcome.is_err();
        slot.started = Some(outcome);
        if failed {
            self.retire_current();
        }
    }

    fn settled(&mut self, settle: Settle) {
        let Some(slot) = self.current.as_mut().filter(|slot| slot.id == settle.slot) else {
            return;
        };
        let Some(host) = settle.host else {
            return;
        };
        if slot
            .health
            .settled(&host, settle.outcome, settle.answers_at_send)
            && !sim_canary!("replacing-never-retires-a-route")
        {
            self.retire_current();
        }
    }

    fn retire_current(&mut self) {
        let Some(mut slot) = self.current.take() else {
            return;
        };
        if let Some(stop) = slot.stop.take() {
            let _ = stop.send(Error::closed());
        }
        for (_, reply) in slot.waiters.drain(..) {
            let _ = reply.send(Err(Error::closed()));
        }
        if let Some(worker) = slot.worker.take() {
            self.starter.retired(worker);
        }
    }
}

impl Slot {
    fn acquired(&mut self, worker: AnonRpcWorker, host: Option<&str>) -> Acquired {
        let answers_at_send = match host {
            Some(host) => self.health.sent(host),
            None => 0,
        };
        Acquired {
            slot: self.id,
            worker,
            answers_at_send,
        }
    }
}

const LATE_START: &str = "the worker did not start in time";
const REASON_READ_MS_MAX: u64 = 1_000;

async fn starting(
    starter: Arc<dyn Starter>,
    net: Arc<dyn Net>,
    ready_timeout: Option<Duration>,
    id: u64,
    mut outcomes: mpsc::Sender<(u64, Result<AnonRpcWorker, Error>)>,
    mut stop_signal: oneshot::Receiver<Error>,
) {
    let deadline_ms = ready_timeout.map(|timeout| {
        let timeout_ms = u64::try_from(timeout.as_millis()).unwrap_or(u64::MAX);
        net.now_ms().saturating_add(timeout_ms)
    });
    let until = || deadline_ms.map(|at| net.sleep_until_ms(at));
    let made = head_or(
        starter.start(),
        if sim_canary!("replacing-wait-outside-ready-timeout") {
            None
        } else {
            until()
        },
    );
    let made = crate::client::guarded(made, &mut stop_signal, |_| false).await;
    let outcome = match start_outcome(made) {
        Ok(worker) => {
            let ready = head_or(worker.ready(), until());
            let ready = match crate::client::guarded(ready, &mut stop_signal, |_| false).await {
                Ok(None) => Ok(Some(
                    Err(late_start(&worker, &*net, &mut stop_signal).await),
                )),
                other => other,
            };
            match start_outcome(ready) {
                Ok(()) => Ok(worker),
                Err(error) => {
                    if sim_canary!("replacing-keeps-a-rejected-worker") {
                        drop(worker);
                    } else {
                        starter.retired(worker);
                    }
                    Err(error)
                }
            }
        }
        Err(error) => Err(error),
    };
    let _ = outcomes.send((id, outcome)).await;
}

async fn late_start(
    worker: &AnonRpcWorker,
    net: &dyn Net,
    stop_signal: &mut oneshot::Receiver<Error>,
) -> Error {
    let bound = if sim_canary!("replacing-reason-read-unbounded") {
        None
    } else {
        Some(net.sleep_until_ms(net.now_ms().saturating_add(REASON_READ_MS_MAX)))
    };
    let read = head_or(worker.boot_waiting(), bound);
    let waiting = crate::client::guarded(read, stop_signal, |_| false).await;
    match waiting {
        Ok(Some(Some(reason))) if !sim_canary!("replacing-late-start-drops-reason") => {
            let error = Error::new(
                ErrorCode::Timeout,
                format!("{LATE_START}: {}", reason.message),
            );
            match reason.kind.as_deref() {
                Some(kind)
                    if !TOR_EXIT_FAILURE_KINDS.contains(&kind)
                        && !sim_canary!("replacing-late-start-drops-kind") =>
                {
                    crate::client::tor_kind(error, kind)
                }
                _ => error,
            }
        }
        _ => Error::new(ErrorCode::Timeout, LATE_START),
    }
}

fn start_outcome<T>(
    outcome: Result<Option<Result<T, Error>>, crate::client::Halt>,
) -> Result<T, Error> {
    match outcome {
        Ok(Some(outcome)) => outcome,
        Ok(None) => Err(Error::new(ErrorCode::Timeout, LATE_START)),
        Err(_) => Err(Error::closed()),
    }
}

pub(crate) async fn head_or<T>(
    work: impl Future<Output = T>,
    deadline: Option<BoxFuture<Result<(), poll_loop::NetError>>>,
) -> Option<T> {
    let Some(mut deadline) = deadline else {
        return Some(work.await);
    };
    let mut work = pin!(work);
    poll_fn(|cx| {
        if let Poll::Ready(done) = work.as_mut().poll(cx) {
            return Poll::Ready(Some(done));
        }
        deadline.as_mut().poll(cx).map(|_| None)
    })
    .await
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[doc(hidden)]
pub enum Outcome {
    Answered,
    Failed,
    Timeout,
    Abandoned,
}

#[derive(Default)]
#[doc(hidden)]
pub struct RouteHealth {
    waiting: BTreeMap<String, u32>,
    failed_hosts: BTreeSet<String>,
    failures: u32,
    answers: u64,
}

impl RouteHealth {
    pub fn sent(&mut self, host: &str) -> u64 {
        if self.waiting.len() < HOSTS_MAX || self.waiting.contains_key(host) {
            *self.waiting.entry(host.to_owned()).or_default() += 1;
        }
        self.answers
    }

    pub fn settled(&mut self, host: &str, outcome: Outcome, answers_at_send: u64) -> bool {
        if let Some(left) = self.waiting.get_mut(host) {
            *left -= 1;
            if *left == 0 {
                self.waiting.remove(host);
            }
        }
        match outcome {
            Outcome::Abandoned => return false,
            Outcome::Answered => {
                self.answers += 1;
                self.failures = 0;
                self.failed_hosts.clear();
                return false;
            }
            Outcome::Failed | Outcome::Timeout => {}
        }
        self.failures = self.failures.saturating_add(1);
        if self.failed_hosts.len() < HOSTS_MAX {
            self.failed_hosts.insert(host.to_owned());
        }
        if self.failures < if self.answers > 0 { 2 } else { 1 } {
            return false;
        }
        if outcome == Outcome::Timeout
            && (self.answers == answers_at_send || sim_canary!("replacing-timeout-ignores-answers"))
        {
            return true;
        }
        self.waiting
            .keys()
            .all(|other| self.failed_hosts.contains(other))
    }
}

fn is_keyed(request: &Request) -> bool {
    request
        .fields
        .as_ref()
        .and_then(|fields| fields.delivered().ok())
        .is_some_and(|entries| {
            matches!(
                crate::fetch::anon_options(&entries).1,
                Some(Value::String(_))
            )
        })
}

#[doc(hidden)]
pub fn host_of(url: &str) -> String {
    match http_url::Url::parse(url) {
        Ok(url) => url.authority().to_ascii_lowercase(),
        Err(_) => url.to_ascii_lowercase(),
    }
}
