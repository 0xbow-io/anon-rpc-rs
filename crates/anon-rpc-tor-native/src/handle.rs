use std::future::poll_fn;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_tor::client::{LinkTransport, StreamId, Target, Transport};
use anon_rpc_tor::rng::SEED_LEN;
use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, Net};

use crate::bounds::{EVENTS_QUEUE_MAX, MAILBOX_MAX};
use crate::config::{Config, Dirs};
use crate::driver::{Driver, Parts};
use crate::event::Event;
use crate::failure::Failure;
use crate::provider;
use crate::storage::{FileDisk, Storage};
use crate::stream::TorStream;

pub(crate) enum Command {
    Bootstrap(oneshot::Sender<Result<(), Failure>>),
    Subscribe(mpsc::Sender<Event>, u64),
    Open {
        isolation: u64,
        owner: u64,
        target: Target,
        mailbox: mpsc::Sender<Command>,
        reply: oneshot::Sender<Result<TorStream, Failure>>,
    },
    Write {
        stream: StreamId,
        bytes: Vec<u8>,
    },
    Shutdown {
        stream: StreamId,
    },
    Recover(oneshot::Sender<Option<Vec<String>>>),
    BootWaiting(oneshot::Sender<Option<Failure>>),
    #[cfg(feature = "sim")]
    Held(oneshot::Sender<(usize, Vec<u32>)>),
    Close(oneshot::Sender<()>),
}

pub(crate) const WHOLE_CLIENT: u64 = 0;
pub(crate) const NOBODY: u64 = u64::MAX;

#[derive(Clone)]
pub struct Tor {
    mailbox: mpsc::Sender<Command>,
    net: Arc<dyn Net>,
    isolation: Result<u64, Failure>,
    owner: u64,
    armed: Option<&'static str>,
}

fn draw_u64(net: &dyn Net) -> Result<u64, Failure> {
    let mut bytes = [0_u8; 8];
    net.fill_entropy(&mut bytes).map_err(Failure::Net)?;
    Ok(u64::from_le_bytes(bytes))
}

impl Tor {
    pub fn start(net: Arc<dyn Net>, config: Config, dirs: Dirs) -> Result<Tor, Failure> {
        dirs.check()?;
        let storage = Storage::threaded(FileDisk::new(dirs), draw_u64(&*net)?)?;
        let (tor, parts) = Tor::prepare(net, config, storage)?;
        let loop_net = Arc::clone(&parts.net);
        let driver = async move {
            let provider = provider::provider(Arc::clone(&parts.net));
            Driver::new(parts, LinkTransport::new(&provider))
                .run()
                .await;
        };
        loop_net.spawn(Box::pin(driver)).map_err(Failure::Net)?;
        Ok(tor)
    }

    pub fn start_with<T>(
        net: Arc<dyn Net>,
        config: Config,
        storage: Storage,
        transport: T,
    ) -> Result<Tor, Failure>
    where
        T: Transport + Send + 'static,
        T::Tls: Send,
    {
        let (tor, parts) = Tor::prepare(net, config, storage)?;
        let loop_net = Arc::clone(&parts.net);
        let driver = Driver::new(parts, transport).run();
        loop_net.spawn(Box::pin(driver)).map_err(Failure::Net)?;
        Ok(tor)
    }

    fn prepare(
        net: Arc<dyn Net>,
        config: Config,
        storage: Storage,
    ) -> Result<(Tor, Parts), Failure> {
        let mut seed = [0_u8; SEED_LEN];
        net.fill_entropy(&mut seed).map_err(Failure::Net)?;
        let (mailbox, commands) = mpsc::channel(MAILBOX_MAX);
        #[cfg(feature = "sim")]
        let armed = config.armed;
        #[cfg(not(feature = "sim"))]
        let armed = None;
        let tor = Tor {
            mailbox,
            net: Arc::clone(&net),
            isolation: Ok(0),
            owner: WHOLE_CLIENT,
            armed,
        };
        let parts = Parts {
            net,
            config,
            storage,
            seed,
            commands,
        };
        Ok((tor, parts))
    }

    #[must_use]
    pub fn isolated(&self) -> Tor {
        let isolation = if sim_canary!(self.armed, "isolation-merged") {
            self.isolation.clone()
        } else {
            draw_u64(&*self.net)
        };
        let owner = match (&isolation, self.owner) {
            (Err(_), WHOLE_CLIENT)
                if !sim_canary!(self.armed, "failed-isolation-sees-every-span") =>
            {
                NOBODY
            }
            (Ok(isolation), WHOLE_CLIENT | NOBODY) => {
                (*isolation).clamp(WHOLE_CLIENT + 1, NOBODY - 1)
            }
            _ => self.owner,
        };
        Tor {
            isolation,
            owner,
            ..self.clone()
        }
    }

    pub fn isolation(&self) -> Option<u64> {
        self.isolation.as_ref().ok().copied()
    }

    pub fn boot_waiting(&self) -> BoxFuture<Option<Failure>> {
        let mailbox = self.mailbox.clone();
        Box::pin(async move { ask(mailbox, Command::BootWaiting).await.flatten() })
    }

    #[cfg(feature = "sim")]
    pub fn backlog(&self) -> BoxFuture<(usize, Vec<u32>)> {
        let mailbox = self.mailbox.clone();
        Box::pin(async move { ask(mailbox, Command::Held).await.unwrap_or_default() })
    }

    pub fn ended(&self) -> bool {
        matches!(self.mailbox.try_send(&mut None), Poll::Ready(Err(_)))
    }

    pub fn bootstrap(&self) -> BoxFuture<Result<(), Failure>> {
        let mailbox = self.mailbox.clone();
        Box::pin(async move {
            ask(mailbox, Command::Bootstrap)
                .await
                .unwrap_or(Err(Failure::Closed))
        })
    }

    pub fn events(&self) -> Events {
        let (sender, receiver) = mpsc::channel(EVENTS_QUEUE_MAX);
        Events {
            mailbox: Some(self.mailbox.clone()),
            subscribe: Some(Command::Subscribe(sender, self.owner)),
            receiver,
        }
    }

    pub fn connect(&self, host: &str, port: u16) -> BoxFuture<Result<TorStream, Failure>> {
        let mailbox = self.mailbox.clone();
        let target = Target {
            host: host.to_owned(),
            port,
        };
        let (isolation, owner) = (self.isolation.clone(), self.owner);
        Box::pin(async move {
            let isolation = isolation?;
            let stream_mailbox = mailbox.clone();
            ask(mailbox, |reply| Command::Open {
                isolation,
                owner,
                target,
                mailbox: stream_mailbox,
                reply,
            })
            .await
            .unwrap_or(Err(Failure::Closed))
        })
    }

    pub fn recover(&self) -> BoxFuture<Option<Vec<String>>> {
        let mailbox = self.mailbox.clone();
        Box::pin(async move { ask(mailbox, Command::Recover).await.flatten() })
    }

    pub fn close(&self) -> BoxFuture<()> {
        let mailbox = self.mailbox.clone();
        Box::pin(async move {
            let _ = ask(mailbox, Command::Close).await;
        })
    }
}

async fn ask<T>(
    mut mailbox: mpsc::Sender<Command>,
    command: impl FnOnce(oneshot::Sender<T>) -> Command,
) -> Option<T> {
    let (reply, answer) = oneshot::channel();
    mailbox.send(command(reply)).await.ok()?;
    answer.await.ok()
}

pub struct Events {
    mailbox: Option<mpsc::Sender<Command>>,
    subscribe: Option<Command>,
    receiver: mpsc::Receiver<Event>,
}

impl Events {
    pub fn poll_next(&mut self, cx: &mut Context<'_>) -> Poll<Option<Event>> {
        if let Some(mailbox) = &mut self.mailbox {
            match mailbox.poll_send(&mut self.subscribe, cx) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(Err(_)) => {
                    self.mailbox = None;
                    return Poll::Ready(None);
                }
                Poll::Ready(Ok(())) => self.mailbox = None,
            }
        }
        self.receiver.poll_recv(cx)
    }

    pub async fn next(&mut self) -> Option<Event> {
        poll_fn(|cx| self.poll_next(cx)).await
    }
}
