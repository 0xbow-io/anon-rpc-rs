use std::future::poll_fn;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_nox::rng::SEED_LEN;
use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, Net};
use tls_stream::TlsConfig;

use crate::bounds::{EVENTS_QUEUE_MAX, MAILBOX_MAX};
use crate::config::{Config, Dirs};
use crate::driver::{Driver, Parts};
use crate::event::Event;
use crate::failure::Failure;
use crate::storage::Storage;
use crate::stream::NoxStream;
use crate::transport::{HttpsTransport, Transport};

pub(crate) enum Command {
    Bootstrap(oneshot::Sender<Result<(), Failure>>),
    Subscribe(mpsc::Sender<Event>),
    Open {
        isolation: u64,
        host: String,
        port: u16,
        mailbox: mpsc::Sender<Command>,
        reply: oneshot::Sender<Result<NoxStream, Failure>>,
    },
    Write {
        stream: u64,
        bytes: Vec<u8>,
    },
    Shutdown {
        stream: u64,
    },
    Rest {
        stream: u64,
    },
    Recover(oneshot::Sender<Option<Vec<String>>>),
    BootWaiting(oneshot::Sender<Option<Failure>>),
    Close(oneshot::Sender<()>),
}

#[derive(Clone)]
pub struct Nox {
    mailbox: mpsc::Sender<Command>,
    net: Arc<dyn Net>,
    isolation: Result<u64, Failure>,
}

fn draw_u64(net: &dyn Net) -> Result<u64, Failure> {
    let mut bytes = [0_u8; 8];
    net.fill_entropy(&mut bytes).map_err(Failure::Net)?;
    Ok(u64::from_le_bytes(bytes))
}

impl Nox {
    pub fn start(
        net: Arc<dyn Net>,
        tls: Arc<TlsConfig>,
        config: Config,
        dirs: Dirs,
    ) -> Result<Nox, Failure> {
        let transport = HttpsTransport::new(Arc::clone(&net), tls);
        Nox::start_with(net, config, dirs, transport)
    }

    pub fn start_with<T: Transport>(
        net: Arc<dyn Net>,
        config: Config,
        dirs: Dirs,
        transport: T,
    ) -> Result<Nox, Failure> {
        config.check()?;
        dirs.check()?;
        let mut seed = [0_u8; SEED_LEN];
        net.fill_entropy(&mut seed).map_err(Failure::Net)?;
        let (mailbox, commands) = mpsc::channel(MAILBOX_MAX);
        let isolation = draw_u64(&*net);
        let parts = Parts {
            net: Arc::clone(&net),
            config,
            storage: Storage::new(Arc::clone(&net), dirs),
            seed,
            commands,
        };
        let driver = Driver::new(parts, transport).run();
        net.spawn(Box::pin(driver)).map_err(Failure::Net)?;
        Ok(Nox {
            mailbox,
            net,
            isolation,
        })
    }

    #[must_use]
    pub fn isolated(&self) -> Nox {
        Nox {
            isolation: draw_u64(&*self.net),
            ..self.clone()
        }
    }

    pub fn isolation(&self) -> Option<u64> {
        self.isolation.as_ref().ok().copied()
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
            subscribe: Some(Command::Subscribe(sender)),
            receiver,
        }
    }

    pub fn connect(&self, host: &str, port: u16) -> BoxFuture<Result<NoxStream, Failure>> {
        let mailbox = self.mailbox.clone();
        let host = host.to_owned();
        let isolation = self.isolation.clone();
        Box::pin(async move {
            let isolation = isolation?;
            let stream_mailbox = mailbox.clone();
            ask(mailbox, |reply| Command::Open {
                isolation,
                host,
                port,
                mailbox: stream_mailbox,
                reply,
            })
            .await
            .unwrap_or(Err(Failure::Closed))
        })
    }

    pub fn boot_waiting(&self) -> BoxFuture<Option<Failure>> {
        let mailbox = self.mailbox.clone();
        Box::pin(async move { ask(mailbox, Command::BootWaiting).await.flatten() })
    }

    pub fn recover(&self) -> BoxFuture<Option<Vec<String>>> {
        let mailbox = self.mailbox.clone();
        Box::pin(async move { ask(mailbox, Command::Recover).await.flatten() })
    }

    pub fn ended(&self) -> bool {
        matches!(self.mailbox.try_send(&mut None), Poll::Ready(Err(_)))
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
