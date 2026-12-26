mod command;
mod conns;
mod output;
mod owners;
mod storage;
mod streams;

use std::collections::{BTreeMap, VecDeque};
use std::future::poll_fn;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_tor::client::{
    Client, ConnId, Input, OUTPUTS_MAX, RequestId, Scope, StreamId, Transport,
};
use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::path::guard::Now;
use anon_rpc_tor::rng::SEED_LEN;
use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, Net, NetError};

use crate::bounds::{CONNS_MAX, FLUSH_MS_MAX, PASSES_MAX, READ_BYTES, STREAMS_MAX};
use crate::config::Config;
use crate::event::{Event, SpanRecord};
use crate::failure::Failure;
use crate::handle::{Command, NOBODY, WHOLE_CLIENT};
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

const DEFERRED_MAX: usize = CONNS_MAX + 2 * STREAMS_MAX;

struct Flush {
    deadline: BoxFuture<Result<(), NetError>>,
    started_ms: u64,
    expired: bool,
    polls: u32,
}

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
    subscribers: Vec<(mpsc::Sender<Event>, u64)>,
    owners: owners::Owners,
    last_progress: Option<String>,
    timer: Option<BoxFuture<Result<(), NetError>>>,
    ticked_ms: u64,
    deferred: VecDeque<Deferred>,
    closing: bool,
    flush: Option<Flush>,
    closers: Vec<oneshot::Sender<()>>,
    read_buf: Box<[u8]>,
    feeding: Feeding,
    armed: Option<&'static str>,
    backlog_bytes_max: usize,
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
        #[cfg(feature = "sim")]
        let backlog_bytes_max = config.backlog_bytes_max;
        #[cfg(not(feature = "sim"))]
        let backlog_bytes_max = crate::bounds::BACKLOG_BYTES_MAX;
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
            owners: owners::Owners::default(),
            last_progress: None,
            timer: None,
            ticked_ms: started.mono_ms,
            deferred: VecDeque::new(),
            closing: false,
            flush: None,
            closers: Vec::new(),
            read_buf: vec![0; READ_BYTES].into_boxed_slice(),
            feeding: Feeding::Idle,
            armed,
            backlog_bytes_max,
        }
    }

    pub(crate) async fn run(mut self) {
        poll_fn(|cx| self.poll_turn(cx)).await;
        let _dit = ecc_field::dit::Guard::set();
        self.finish();
        drop(self);
    }

    fn poll_turn(&mut self, cx: &mut Context<'_>) -> Poll<()> {
        let _dit = ecc_field::dit::Guard::set();
        for _ in 0..PASSES_MAX {
            if self.flush.is_some() {
                return self.poll_flush(cx);
            }
            let progressed = self.pass(cx);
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
        if self.flush.is_some() && !sim_canary!(self.armed, "flush-keeps-client-running") {
            return true;
        }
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
        self.offer_each(event, |_| true);
    }

    fn publish_span(&mut self, scope: Scope, span: SpanRecord) {
        let owner = match scope {
            Scope::Client => None,
            Scope::Isolation(isolation) => Some(self.owners.owner_of(isolation.0)),
            Scope::Shared | Scope::Unattributed => Some(None),
        };
        let armed = self.armed;
        let owner = if sim_canary!(armed, "spans-reach-another-owner") {
            owner.map(|owner| owner.map(|owner| self.another_owner(owner)))
        } else {
            owner
        };
        self.offer_each(&Event::Span(span), |subscribed| {
            subscribed == WHOLE_CLIENT
                || owner.is_none_or(|owner| owner == Some(subscribed))
                || sim_canary!(armed, "spans-reach-every-owner")
        });
    }

    fn another_owner(&self, owner: u64) -> u64 {
        let others = self.subscribers.iter().map(|(_, other)| *other);
        others
            .filter(|other| ![WHOLE_CLIENT, NOBODY, owner].contains(other))
            .min()
            .unwrap_or(owner)
    }

    fn offer_each(&mut self, event: &Event, sees: impl Fn(u64) -> bool) {
        let mut gone = Vec::new();
        self.subscribers.retain(|(subscriber, subscribed)| {
            let kept = !sees(*subscribed) || offer(subscriber, event.clone());
            if !kept {
                gone.push(*subscribed);
            }
            kept
        });
        for owner in gone {
            let held = self.subscribers.iter().any(|(_, other)| *other == owner);
            if !held && owner != WHOLE_CLIENT && owner != NOBODY {
                self.owners.forget(owner);
            }
        }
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
        let span = SpanRecord {
            component,
            event,
            at_ms,
            elapsed_ms: at_ms.saturating_sub(started_ms),
            detail: detail.to_owned(),
        };
        let scope = if component == "net" {
            Scope::Shared
        } else {
            Scope::Client
        };
        self.publish_span(scope, span);
    }

    fn finish(&mut self) {
        self.release();
        self.flush = None;
        for closer in self.closers.drain(..) {
            let _ = closer.send(());
        }
    }

    fn release(&mut self) {
        for waiter in self.waiters.drain(..) {
            drop(waiter.send(Err(Failure::Closed)));
        }
        for (_, open) in std::mem::take(&mut self.opens) {
            drop(open.reply.send(Err(Failure::Closed)));
        }
        self.streams = streams::Streams::default();
        self.conns = conns::Conns::default();
        self.timer = None;
        self.deferred.clear();
    }

    fn start_flush(&mut self) {
        let started_ms = self.net.now_ms();
        self.flush = Some(Flush {
            deadline: self
                .net
                .sleep_until_ms(started_ms.saturating_add(FLUSH_MS_MAX)),
            started_ms,
            expired: false,
            polls: 0,
        });
    }

    fn poll_flush(&mut self, cx: &mut Context<'_>) -> Poll<()> {
        if sim_canary!(self.armed, "flush-keeps-client-running") {
            let _ = self.pass(cx);
        } else {
            self.refuse_commands(cx);
        }
        if sim_canary!(self.armed, "flush-spins") {
            if let Ok(client) = &mut self.client {
                client.save_state();
            }
            self.drain();
            cx.waker().wake_by_ref();
        }
        self.flush_stores(cx);
        let Some(flush) = self.flush.as_mut() else {
            return Poll::Ready(());
        };
        flush.polls = flush.polls.saturating_add(1);
        if !flush.expired && flush.deadline.as_mut().poll(cx).is_ready() {
            flush.expired = !sim_canary!(self.armed, "flush-ignores-deadline");
        }
        let unfinished = self.storage.storing();
        if unfinished > 0 && !flush.expired {
            return Poll::Pending;
        }
        let (started_ms, polls) = (flush.started_ms, flush.polls);
        let detail = format!("{polls} polls, {unfinished} stores unfinished");
        self.span("storage", "flush", started_ms, &detail);
        Poll::Ready(())
    }
}

fn offer<T>(sender: &mpsc::Sender<T>, value: T) -> bool {
    !matches!(sender.try_send(&mut Some(value)), Poll::Ready(Err(_)))
}
