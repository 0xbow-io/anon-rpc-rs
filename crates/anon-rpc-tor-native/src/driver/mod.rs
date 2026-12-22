mod command;
mod conns;
mod output;
mod storage;
mod streams;

use std::collections::{BTreeMap, VecDeque};
use std::future::poll_fn;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_tor::client::{Client, ConnId, Input, OUTPUTS_MAX, RequestId, StreamId, Transport};
use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::path::guard::Now;
use anon_rpc_tor::rng::SEED_LEN;
use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, Net, NetError};

use crate::bounds::{CONNS_MAX, PASSES_MAX, READ_BYTES, STREAMS_MAX};
use crate::config::Config;
use crate::event::{Event, SpanRecord};
use crate::failure::Failure;
use crate::handle::Command;
use crate::storage::Storage;
use crate::stream::TorStream;

pub(crate) struct Parts {
    pub(crate) net: Arc<dyn Net>,
    pub(crate) config: Config,
    pub(crate) storage: Storage,
    pub(crate) seed: [u8; SEED_LEN],
    pub(crate) commands: mpsc::Receiver<Command>,
}

pub(crate) struct Open {
    reply: oneshot::Sender<Result<TorStream, Failure>>,
    mailbox: mpsc::Sender<Command>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Boot {
    Idle,
    Running,
    Ready,
    Failed(Failure),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Deferred {
    ConnLost(ConnId),
    ConnectFailed(ConnId),
    Release(StreamId),
}

const DEFERRED_MAX: usize = CONNS_MAX + STREAMS_MAX;

pub(crate) struct Driver<T: Transport> {
    net: Arc<dyn Net>,
    client: Result<Client<T>, Failure>,
    commands: mpsc::Receiver<Command>,
    storage: storage::Pending,
    conns: conns::Conns,
    streams: streams::Streams,
    opens: BTreeMap<RequestId, Open>,
    next_request: u64,
    boot: Boot,
    waiters: Vec<oneshot::Sender<Result<(), Failure>>>,
    subscribers: Vec<mpsc::Sender<Event>>,
    last_progress: Option<String>,
    timer: Option<BoxFuture<Result<(), NetError>>>,
    ticked_ms: u64,
    deferred: VecDeque<Deferred>,
    closing: bool,
    flushing: bool,
    closers: Vec<oneshot::Sender<()>>,
    read_buf: Box<[u8]>,
    feeding: Feeding,
    armed: Option<&'static str>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Feeding {
    Idle,
    Conn(ConnId),
    Other,
}

fn now(net: &dyn Net) -> Now {
    Now {
        wall_s: net.unix_time_s(),
        mono_ms: net.now_ms(),
    }
}

impl<T: Transport> Driver<T> {
    pub(crate) fn new(parts: Parts, transport: T) -> Driver<T> {
        let Parts {
            net,
            config,
            storage,
            seed,
            commands,
        } = parts;
        #[cfg(feature = "sim")]
        let armed = config.armed;
        #[cfg(not(feature = "sim"))]
        let armed = None;
        let started = now(&*net);
        let client = Client::new(config.network, transport, &seed, started).map_err(|error| {
            Failure::tor(
                Kind::BadApiUsage,
                format!("the Tor configuration: {error:?}"),
            )
        });
        Driver {
            net,
            client,
            commands,
            storage: storage::Pending::new(storage),
            conns: conns::Conns::default(),
            streams: streams::Streams::default(),
            opens: BTreeMap::new(),
            next_request: 0,
            boot: Boot::Idle,
            waiters: Vec::new(),
            subscribers: Vec::new(),
            last_progress: None,
            timer: None,
            ticked_ms: started.mono_ms,
            deferred: VecDeque::new(),
            closing: false,
            flushing: false,
            closers: Vec::new(),
            read_buf: vec![0; READ_BYTES].into_boxed_slice(),
            feeding: Feeding::Idle,
            armed,
        }
    }

    pub(crate) async fn run(mut self) {
        poll_fn(|cx| self.poll_turn(cx)).await;
        self.finish();
    }

    fn poll_turn(&mut self, cx: &mut Context<'_>) -> Poll<()> {
        for _ in 0..PASSES_MAX {
            let progressed = self.pass(cx);
            if self.flushing && self.storage.storing() == 0 {
                self.closing = true;
            }
            if self.closing {
                return Poll::Ready(());
            }
            if !progressed {
                return Poll::Pending;
            }
        }
        cx.waker().wake_by_ref();
        Poll::Pending
    }

    fn pass(&mut self, cx: &mut Context<'_>) -> bool {
        self.tick_if_moved(false);
        let mut progressed = self.poll_commands(cx);
        progressed |= self.poll_dialing(cx);
        progressed |= self.poll_conns(cx);
        progressed |= self.poll_storage(cx);
        progressed |= self.poll_timer(cx);
        progressed |= self.poll_streams(cx);
        progressed |= self.run_deferred();
        progressed
    }

    fn feed(&mut self, input: Input<'_>) {
        assert!(self.feeding == Feeding::Idle, "a feed never nests");
        let Ok(client) = &mut self.client else {
            return;
        };
        self.feeding = match input {
            Input::Connected { conn } | Input::Received { conn, .. } => Feeding::Conn(conn),
            _ => Feeding::Other,
        };
        client.handle(input);
        self.drain();
        self.feeding = Feeding::Idle;
    }

    fn drain(&mut self) {
        for _ in 0..OUTPUTS_MAX {
            let Ok(client) = &mut self.client else {
                return;
            };
            let Some(output) = client.poll_output() else {
                return;
            };
            self.dispatch(output);
        }
    }

    fn tick_if_moved(&mut self, forced: bool) {
        let now = now(&*self.net);
        if now.mono_ms <= self.ticked_ms && !forced {
            return;
        }
        self.ticked_ms = self.ticked_ms.max(now.mono_ms);
        self.feed(Input::Tick { now });
    }

    fn poll_timer(&mut self, cx: &mut Context<'_>) -> bool {
        let Some(timer) = self.timer.as_mut() else {
            return false;
        };
        match timer.as_mut().poll(cx) {
            Poll::Pending => false,
            Poll::Ready(Ok(())) => {
                self.timer = None;
                self.tick_if_moved(true);
                true
            }
            Poll::Ready(Err(_)) => {
                self.timer = None;
                self.closing = true;
                true
            }
        }
    }

    fn defer(&mut self, deferred: Deferred) {
        assert!(self.deferred.len() < DEFERRED_MAX);
        self.deferred.push_back(deferred);
    }

    fn run_deferred(&mut self) -> bool {
        let mut progressed = false;
        for _ in 0..DEFERRED_MAX {
            let Some(deferred) = self.deferred.pop_front() else {
                break;
            };
            progressed = true;
            match deferred {
                Deferred::ConnLost(conn) => self.feed(Input::Closed { conn }),
                Deferred::ConnectFailed(conn) => self.feed(Input::ConnectFailed { conn }),
                Deferred::Release(stream) => self.feed(Input::Release { stream }),
            }
        }
        progressed
    }

    fn publish(&mut self, event: &Event) {
        self.subscribers
            .retain(|subscriber| offer(subscriber, event.clone()));
    }

    fn span(
        &mut self,
        component: &'static str,
        event: &'static str,
        started_ms: u64,
        detail: &str,
    ) {
        if self.subscribers.is_empty() {
            return;
        }
        let at_ms = self.net.now_ms();
        self.publish(&Event::Span(SpanRecord {
            component,
            event,
            at_ms,
            elapsed_ms: at_ms.saturating_sub(started_ms),
            detail: detail.to_owned(),
        }));
    }

    fn finish(&mut self) {
        for closer in self.closers.drain(..) {
            let _ = closer.send(());
        }
        for waiter in self.waiters.drain(..) {
            drop(waiter.send(Err(Failure::Closed)));
        }
        for (_, open) in std::mem::take(&mut self.opens) {
            drop(open.reply.send(Err(Failure::Closed)));
        }
        self.streams = streams::Streams::default();
        self.conns = conns::Conns::default();
        self.timer = None;
    }
}

fn offer<T>(sender: &mpsc::Sender<T>, value: T) -> bool {
    let mut cx = Context::from_waker(std::task::Waker::noop());
    !matches!(
        sender.poll_send(&mut Some(value), &mut cx),
        Poll::Ready(Err(_))
    )
}
