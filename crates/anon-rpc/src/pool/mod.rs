mod actor;
mod flags;

use std::{fmt, sync::Arc, time::Duration};

use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, Net};

use crate::{
    AnonRpcWorker, Error, ErrorCode, Request, Response,
    replacing::{Replacing, Starter},
    tor::offer,
};

pub(crate) const POOL_MAILBOX_MAX: u32 = 256;
pub(crate) const POOL_CALLS_MAX: u32 = 4096;
pub(crate) const POOL_WORKERS_MAX: u32 = 4096;
pub(crate) const RELEASES_MAX: u32 = POOL_WORKERS_MAX + 1;

const _: () = assert!(RELEASES_MAX > POOL_WORKERS_MAX);

#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct WorkerPoolOptions {
    pub max_workers: usize,
    pub spare: usize,
    pub idle_close: Option<Duration>,
    pub call_timeout: Option<Duration>,
    pub ready_timeout: Option<Duration>,
}

impl WorkerPoolOptions {
    pub fn new(max_workers: usize) -> WorkerPoolOptions {
        WorkerPoolOptions {
            max_workers,
            spare: 0,
            idle_close: None,
            call_timeout: None,
            ready_timeout: None,
        }
    }

    pub fn check(&self) -> Result<(), Error> {
        if self.max_workers == 0 && !sim_canary!("pool-takes-zero-workers") {
            return Err(Error::new(
                ErrorCode::Unsupported,
                "max_workers must be at least 1",
            ));
        }
        if self.max_workers > POOL_WORKERS_MAX as usize {
            return Err(Error::new(
                ErrorCode::Unsupported,
                "max_workers must be at most 4096",
            ));
        }
        if self.spare > self.max_workers {
            return Err(Error::new(
                ErrorCode::Unsupported,
                "spare must not exceed max_workers",
            ));
        }
        Ok(())
    }
}

#[derive(Clone)]
pub struct WorkerPool {
    handle: Arc<PoolHandle>,
}

impl fmt::Debug for WorkerPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkerPool").finish_non_exhaustive()
    }
}

pub(crate) struct Lines {
    mailbox: mpsc::Sender<Command>,
    releases: mpsc::Sender<Release>,
    dirty: flags::Dirty,
    // Bound: one message per group handle, which closes once.
    closing: std::sync::mpsc::Sender<Closed>,
    flags: flags::Flags,
}

pub(crate) type Channels = Arc<Lines>;

pub(crate) type Closed = (String, Arc<flags::Binding>);

struct PoolHandle {
    channels: Channels,
}

impl Drop for PoolHandle {
    fn drop(&mut self) {
        self.close();
    }
}

impl PoolHandle {
    fn close(&self) {
        if self.channels.flags.close() {
            offer(&self.channels.mailbox, Command::Close);
        }
    }
}

pub(crate) enum Command {
    Touch {
        key: String,
        binding: Arc<flags::Binding>,
        idle_close: Option<Duration>,
    },
    Begin {
        key: Option<String>,
        binding: Arc<flags::Binding>,
        idle_close: Option<Duration>,
        reply: oneshot::Sender<Result<(Replacing, Arc<flags::Tally>), Error>>,
    },
    Start {
        use_id: u64,
        reply: oneshot::Sender<Result<AnonRpcWorker, Error>>,
    },
    SpareFailed(u64),
    IdleFire {
        group: u64,
        generation: u64,
    },
    DeadlineFire(u64),
    Close,
    #[cfg(feature = "test-route")]
    Waiting(oneshot::Sender<u32>),
}

pub(crate) enum Release {
    Tallied,
    Retired(AnonRpcWorker),
}

fn release(releases: &mpsc::Sender<Release>, release: Release) {
    let sent = releases.try_send(&mut Some(release));
    assert!(
        sent.is_ready() || sim_canary!("pool-ends-a-call-on-a-full-queue"),
        "the release queue holds every retired worker and one tally"
    );
}

fn end(channels: &Lines, tally: &flags::Tally, ended: flags::End) {
    if sim_canary!("pool-ends-a-call-on-a-full-queue") {
        if channels
            .releases
            .try_send(&mut Some(Release::Tallied))
            .is_ready()
        {
            tally.add(ended);
        }
        return;
    }
    tally.add(ended);
    if channels.dirty.raise() {
        release(&channels.releases, Release::Tallied);
    }
}

impl WorkerPool {
    pub fn new<F>(start: F, options: WorkerPoolOptions) -> Result<WorkerPool, Error>
    where
        F: Fn() -> AnonRpcWorker + Send + Sync + 'static,
    {
        options.check()?;
        let config = poll_loop::RuntimeConfig {
            name: "anon-rpc-pool".to_owned(),
            storage_dir: None,
        };
        let runtime = poll_loop::Runtime::start(config).map_err(|_| {
            Error::new(
                ErrorCode::InternalError,
                "cannot start the pool's network thread",
            )
        })?;
        let net: Arc<dyn Net> = Arc::new(runtime);
        WorkerPool::on(start, options, &net)
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub fn for_tests<F>(
        start: F,
        options: WorkerPoolOptions,
        net: &Arc<dyn Net>,
    ) -> Result<WorkerPool, Error>
    where
        F: Fn() -> AnonRpcWorker + Send + Sync + 'static,
    {
        options.check()?;
        WorkerPool::on(start, options, net)
    }

    fn on<F>(start: F, options: WorkerPoolOptions, net: &Arc<dyn Net>) -> Result<WorkerPool, Error>
    where
        F: Fn() -> AnonRpcWorker + Send + Sync + 'static,
    {
        let channels = actor::spawn(Arc::new(start), options, net)?;
        Ok(WorkerPool {
            handle: Arc::new(PoolHandle { channels }),
        })
    }

    pub fn group(&self, key: &str) -> Result<AnonRpcWorker, Error> {
        self.group_in(key, None)
    }

    pub fn group_with_idle_close(
        &self,
        key: &str,
        idle_close: Duration,
    ) -> Result<AnonRpcWorker, Error> {
        self.group_in(key, Some(idle_close))
    }

    fn group_in(&self, key: &str, idle_close: Option<Duration>) -> Result<AnonRpcWorker, Error> {
        if self.handle.channels.flags.is_closed() {
            return Err(Error::closed());
        }
        let channels = self.handle.channels.clone();
        let binding = Arc::new(flags::Binding::new());
        offer(
            &channels.mailbox,
            Command::Touch {
                key: key.to_owned(),
                binding: binding.clone(),
                idle_close,
            },
        );
        Ok(AnonRpcWorker::with_group(Arc::new(Group {
            channels,
            binding,
            key: key.to_owned(),
            idle_close,
        })))
    }

    pub fn close(&self) {
        self.handle.close();
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub async fn waiting_for_tests(&self) -> u32 {
        let (reply, answer) = oneshot::channel();
        if self
            .handle
            .channels
            .mailbox
            .clone()
            .send(Command::Waiting(reply))
            .await
            .is_err()
        {
            return 0;
        }
        answer.await.unwrap_or(0)
    }
}

pub(crate) struct Group {
    channels: Channels,
    binding: Arc<flags::Binding>,
    key: String,
    idle_close: Option<Duration>,
}

impl Drop for Group {
    fn drop(&mut self) {
        if sim_canary!("pool-ends-a-call-on-a-full-queue") {
            offer(&self.channels.releases, Release::Tallied);
        }
    }
}

struct Call {
    channels: Channels,
    tally: Arc<flags::Tally>,
}

struct Busy(Option<Call>);

impl Busy {
    fn answered(mut self) -> Reading {
        let call = self.0.take();
        if let Some(call) = &call {
            end(&call.channels, &call.tally, flags::End::Answered);
        }
        Reading(call)
    }
}

impl Drop for Busy {
    fn drop(&mut self) {
        if let Some(call) = &self.0 {
            end(&call.channels, &call.tally, flags::End::Busy);
        }
    }
}

struct Reading(Option<Call>);

impl Drop for Reading {
    fn drop(&mut self) {
        if let Some(call) = &self.0 {
            end(&call.channels, &call.tally, flags::End::Reading);
        }
    }
}

impl Group {
    async fn begin(&self) -> Result<(Busy, Replacing), Error> {
        let (reply, answer) = oneshot::channel();
        self.channels
            .mailbox
            .clone()
            .send(Command::Begin {
                key: self.binding.group().is_none().then(|| self.key.clone()),
                binding: self.binding.clone(),
                idle_close: self.idle_close,
                reply,
            })
            .await
            .map_err(|_| Error::closed())?;
        let (replacing, tally) = answer.await.map_err(|_| Error::closed())??;
        let busy = Busy(Some(Call {
            channels: self.channels.clone(),
            tally,
        }));
        Ok((busy, replacing))
    }

    pub(crate) async fn ready(&self) -> Result<(), Error> {
        let (_busy, replacing) = self.begin().await?;
        replacing.ready().await
    }

    pub(crate) async fn fetch(&self, request: Request) -> Result<Response, Error> {
        let (busy, replacing) = self.begin().await?;
        let response = replacing.fetch(request).await?;
        let reading = busy.answered();
        Ok(response.map_body(|body| body.holding(reading)))
    }

    pub(crate) fn close(&self) {
        if self.binding.close() {
            let _ = self
                .channels
                .closing
                .send((self.key.clone(), self.binding.clone()));
            offer(&self.channels.mailbox, Command::Close);
        }
    }
}

struct PoolStarter {
    channels: Channels,
    use_id: u64,
}

impl Starter for PoolStarter {
    fn start(&self) -> BoxFuture<Result<AnonRpcWorker, Error>> {
        let mut mailbox = self.channels.mailbox.clone();
        let use_id = self.use_id;
        Box::pin(async move {
            let (reply, answer) = oneshot::channel();
            mailbox
                .send(Command::Start { use_id, reply })
                .await
                .map_err(|_| Error::closed())?;
            answer.await.map_err(|_| Error::closed())?
        })
    }

    fn retired(&self, worker: AnonRpcWorker) {
        release(&self.channels.releases, Release::Retired(worker));
    }
}
