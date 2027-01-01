use std::future::poll_fn;
use std::net::{IpAddr, SocketAddr};
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::route::Topology;
use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, Net};
use tls_stream::TlsConfig;

use crate::bounds::{EVENTS_QUEUE_MAX, MAILBOX_MAX, ROUTES_MAX};
use crate::client::{Client, Parts};
use crate::config::{Config, Dirs};
use crate::event::Event;
use crate::failure::Failure;
use crate::signed::Signed;
use crate::stream::NymStream;
use crate::tunnel;

#[derive(Clone, Debug)]
pub struct Fetched {
    pub topology: Arc<Topology>,
    pub again_ms: u64,
    pub aged: bool,
}

pub trait Directory: Send + 'static {
    fn fetch(self: Box<Self>) -> BoxFuture<(Box<dyn Directory>, Result<Fetched, Failure>)>;
}

type Tunnel = mpsc::Sender<tunnel::Command>;

pub(crate) struct Routed {
    pub(crate) tunnel: Tunnel,
    pub(crate) lease: oneshot::Sender<()>,
}

pub(crate) struct Route {
    pub(crate) isolation: u64,
    pub(crate) host: Option<String>,
    pub(crate) reply: oneshot::Sender<Result<Routed, Failure>>,
}

pub(crate) struct Expected {
    pub(crate) isolation: u64,
    pub(crate) host: String,
}

pub(crate) enum Command {
    Bootstrap(u64, oneshot::Sender<Result<(), Failure>>),
    Route(Route),
    Expect(Expected),
    Subscribe(mpsc::Sender<Event>),
    BootWaiting(oneshot::Sender<Option<Failure>>),
    Close(oneshot::Sender<()>),
}

#[derive(Clone)]
pub struct Nym {
    mailbox: mpsc::Sender<Command>,
    net: Arc<dyn Net>,
    isolation: Result<u64, Failure>,
}

fn draw_u64(net: &dyn Net) -> Result<u64, Failure> {
    let mut bytes = [0u8; 8];
    net.fill_entropy(&mut bytes).map_err(Failure::Net)?;
    Ok(u64::from_le_bytes(bytes))
}

impl Nym {
    pub fn start(
        net: Arc<dyn Net>,
        tls: Arc<TlsConfig>,
        config: Config,
        dirs: Dirs,
    ) -> Result<Nym, Failure> {
        let cache_dir = dirs.cache_dir.clone();
        let directory = Signed::new(Arc::clone(&net), Arc::clone(&tls), cache_dir);
        Nym::start_with(net, tls, config, dirs, directory)
    }

    pub fn start_with(
        net: Arc<dyn Net>,
        tls: Arc<TlsConfig>,
        config: Config,
        dirs: Dirs,
        directory: impl Directory,
    ) -> Result<Nym, Failure> {
        config.check()?;
        dirs.check()?;
        let (mailbox, commands) = mpsc::channel(MAILBOX_MAX);
        let isolation = draw_u64(&*net);
        let parts = Parts {
            net: Arc::clone(&net),
            tls,
            config,
            dirs,
            directory: Box::new(directory),
            commands,
        };
        let client = Client::new(parts)?;
        net.spawn(Box::pin(client.run())).map_err(Failure::Net)?;
        Ok(Nym {
            mailbox,
            net,
            isolation,
        })
    }

    #[must_use]
    pub fn isolated(&self) -> Nym {
        if sim_canary!("isolation-merged") {
            return self.clone();
        }
        Nym {
            isolation: draw_u64(&*self.net),
            ..self.clone()
        }
    }

    pub fn ended(&self) -> bool {
        matches!(self.mailbox.try_send(&mut None), Poll::Ready(Err(_)))
    }

    pub fn bootstrap(&self) -> BoxFuture<Result<(), Failure>> {
        let (mailbox, isolation) = (self.mailbox.clone(), self.isolation.clone());
        Box::pin(async move {
            let isolation = isolation?;
            let booted = ask(mailbox, |reply| Command::Bootstrap(isolation, reply)).await;
            booted.unwrap_or(Err(Failure::Closed))
        })
    }

    pub fn boot_waiting(&self) -> BoxFuture<Option<Failure>> {
        let mailbox = self.mailbox.clone();
        Box::pin(async move { ask(mailbox, Command::BootWaiting).await.flatten() })
    }

    pub fn expect(&self, host: &str) {
        let named = host.trim_matches(['[', ']']).parse::<IpAddr>().is_err();
        if let (true, Ok(isolation)) = (named, &self.isolation) {
            let expected = Expected {
                isolation: *isolation,
                host: host.to_ascii_lowercase(),
            };
            let _ = self.mailbox.try_send(&mut Some(Command::Expect(expected)));
        }
    }

    pub fn connect(&self, host: &str, port: u16) -> BoxFuture<Result<NymStream, Failure>> {
        let (mailbox, isolation) = (self.mailbox.clone(), self.isolation.clone());
        let host = host.to_ascii_lowercase();
        Box::pin(async move {
            let isolation = isolation?;
            for _ in 0..ROUTES_MAX {
                let opened = open(mailbox.clone(), isolation, &host, port).await?;
                if let Some(stream) = opened {
                    return Ok(stream);
                }
                if sim_canary!("ended-client-fails-the-call") {
                    return Err(Failure::Closed);
                }
            }
            let detail = "each client ended before the stream opened";
            Err(Failure::nym(Kind::ExitUnavailable, detail))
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

    pub fn close(&self) -> BoxFuture<()> {
        let mailbox = self.mailbox.clone();
        Box::pin(async move {
            let _ = ask(mailbox, Command::Close).await;
        })
    }
}

async fn open(
    mailbox: mpsc::Sender<Command>,
    isolation: u64,
    host: &str,
    port: u16,
) -> Result<Option<NymStream>, Failure> {
    let address = host.trim_matches(['[', ']']).parse::<IpAddr>().ok();
    let named = address.is_none().then(|| host.to_owned());
    let tunnel = ask(mailbox, |reply| {
        Command::Route(Route {
            isolation,
            host: named,
            reply,
        })
    });
    let Routed { tunnel, lease } = tunnel.await.unwrap_or(Err(Failure::Closed))?;
    let address = match address {
        Some(address) => address,
        None => match resolve(tunnel.clone(), host.to_owned()).await? {
            Some(address) => address,
            None => return Ok(None),
        },
    };
    let remote = SocketAddr::new(address, port);
    let opened = ask(tunnel, |reply| tunnel::Command::Connect { remote, reply });
    let opened = opened.await;
    drop(lease);
    opened.transpose()
}

async fn resolve(tunnel: Tunnel, host: String) -> Result<Option<IpAddr>, Failure> {
    let detail = format!("{host} has no address");
    let found = ask(tunnel, |reply| tunnel::Command::Resolve {
        host,
        reply: Some(reply),
    });
    let Some(found) = found.await else {
        return Ok(None);
    };
    match found?.first() {
        Some(first) => Ok(Some(*first)),
        None => Err(Failure::nym(Kind::RemoteHostNotFound, detail)),
    }
}

async fn ask<C, T>(
    mut mailbox: mpsc::Sender<C>,
    command: impl FnOnce(oneshot::Sender<T>) -> C,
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
                Poll::Ready(sent) => {
                    self.mailbox = None;
                    if sent.is_err() {
                        return Poll::Ready(None);
                    }
                }
            }
        }
        self.receiver.poll_recv(cx)
    }

    pub async fn next(&mut self) -> Option<Event> {
        poll_fn(|cx| self.poll_next(cx)).await
    }
}
