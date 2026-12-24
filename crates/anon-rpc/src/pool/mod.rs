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
pub(crate) const RELEASES_MAX: u32 = 2 * POOL_CALLS_MAX + POOL_WORKERS_MAX + 64;

const _: () = assert!(RELEASES_MAX > 2 * POOL_CALLS_MAX + POOL_WORKERS_MAX);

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

#[derive(Clone)]
pub(crate) struct Channels {
    mailbox: mpsc::Sender<Command>,
    releases: mpsc::Sender<Release>,
}

struct PoolHandle {
    channels: Channels,
    flags: flags::Flags,
}

impl Drop for PoolHandle {
    fn drop(&mut self) {
        self.close();
    }
}

impl PoolHandle {
    fn close(&self) {
        if self.flags.close() {
            offer(&self.channels.mailbox, Command::Close);
        }
    }
}

pub(crate) enum Command {
    Touch {
        key: String,
        handle: u64,
        idle_close: Option<Duration>,
    },
    Begin {
        key: String,
        handle: u64,
        idle_close: Option<Duration>,
        reply: oneshot::Sender<Result<(u64, Replacing), Error>>,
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
    CloseGroup(u64),
    Close,
    #[cfg(feature = "test-route")]
    Waiting(oneshot::Sender<u32>),
}

pub(crate) enum Release {
    EndBusy(u64),
    Answered(u64),
    EndReading(u64),
    Retired(AnonRpcWorker),
    Forget { handle: u64, closed: bool },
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
            handle: Arc::new(PoolHandle {
                channels,
                flags: flags::Flags::new(),
            }),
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
        if self.handle.flags.is_closed() {
            return Err(Error::closed());
        }
        let handle = self.handle.flags.next_handle();
        let channels = self.handle.channels.clone();
        offer(
            &channels.mailbox,
            Command::Touch {
                key: key.to_owned(),
                handle,
                idle_close,
            },
        );
        Ok(AnonRpcWorker::with_group(Arc::new(Group {
            channels,
            handle,
            key: key.to_owned(),
            idle_close,
            closing: flags::Closing::new(),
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
    handle: u64,
    key: String,
    idle_close: Option<Duration>,
    closing: flags::Closing,
}

impl Drop for Group {
    fn drop(&mut self) {
        let forget = Release::Forget {
            handle: self.handle,
            closed: self.closing.is_closed(),
        };
        offer(&self.channels.releases, forget);
    }
}

struct Busy {
    releases: mpsc::Sender<Release>,
    use_id: u64,
    armed: bool,
}

impl Drop for Busy {
    fn drop(&mut self) {
        if self.armed {
            offer(&self.releases, Release::EndBusy(self.use_id));
        }
    }
}

struct Reading {
    releases: mpsc::Sender<Release>,
    use_id: u64,
}

impl Drop for Reading {
    fn drop(&mut self) {
        offer(&self.releases, Release::EndReading(self.use_id));
    }
}

impl Group {
    async fn begin(&self) -> Result<(Busy, Replacing), Error> {
        let (reply, answer) = oneshot::channel();
        self.channels
            .mailbox
            .clone()
            .send(Command::Begin {
                key: self.key.clone(),
                handle: self.handle,
                idle_close: self.idle_close,
                reply,
            })
            .await
            .map_err(|_| Error::closed())?;
        let (use_id, replacing) = answer.await.map_err(|_| Error::closed())??;
        let busy = Busy {
            releases: self.channels.releases.clone(),
            use_id,
            armed: true,
        };
        Ok((busy, replacing))
    }

    pub(crate) async fn ready(&self) -> Result<(), Error> {
        let (_busy, replacing) = self.begin().await?;
        replacing.ready().await
    }

    pub(crate) async fn fetch(&self, request: Request) -> Result<Response, Error> {
        let (mut busy, replacing) = self.begin().await?;
        let response = replacing.fetch(request).await?;
        busy.armed = false;
        offer(&self.channels.releases, Release::Answered(busy.use_id));
        let reading = Reading {
            releases: self.channels.releases.clone(),
            use_id: busy.use_id,
        };
        Ok(response.map_body(|body| body.holding(reading)))
    }

    pub(crate) fn close(&self) {
        self.closing.close();
        offer(&self.channels.mailbox, Command::CloseGroup(self.handle));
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
        offer(&self.channels.releases, Release::Retired(worker));
    }
}
