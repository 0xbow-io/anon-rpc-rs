use std::collections::{BTreeMap, BTreeSet};
use std::future::poll_fn;
use std::path::PathBuf;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::route::Topology;
use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, Net, NetError};
use tls_stream::TlsConfig;

use crate::bounds::{
    BOOT_WAITERS_MAX, COMMANDS_PER_PASS_MAX, GATEWAYS_TRIED_MAX, IDLE_CLOSE_MS, LIMIT_WAIT_MS,
    MAILBOX_MAX, OPENS_MAX, PASSES_MAX, REFRESH_MS, STATUS_MAX, STORE_MS_MAX, SUBSCRIBERS_MAX,
    TURN_DRAIN_MS_MAX, TURN_MS,
};
use crate::config::{Config, Dirs};
use crate::event::Event;
use crate::failure::Failure;
use crate::handle::{Command, Directory, Expected, Fetched, Route, Routed};
use crate::kept::{self, Kept};
use crate::tunnel::{self, Actor, Status};

type Loading = BoxFuture<Result<Option<Vec<u8>>, NetError>>;
type Storing = BoxFuture<Result<(), NetError>>;
type Fetching = BoxFuture<(Box<dyn Directory>, Result<Fetched, Failure>)>;

pub(crate) struct Parts {
    pub(crate) net: Arc<dyn Net>,
    pub(crate) tls: Arc<TlsConfig>,
    pub(crate) config: Config,
    pub(crate) dirs: Dirs,
    pub(crate) directory: Box<dyn Directory>,
    pub(crate) commands: mpsc::Receiver<Command>,
}

enum Waiter {
    Boot(oneshot::Sender<Result<(), Failure>>),
    Route(Route),
}

struct Waiting {
    isolation: u64,
    since_ms: u64,
    waiter: Waiter,
}

struct Slot {
    tunnel: mpsc::Sender<tunnel::Command>,
    status: mpsc::Receiver<Status>,
    _alive: oneshot::Sender<()>,
    used_since_ms: Option<u64>,
    kept_for: Option<u64>,
    ready: bool,
    idle_since_ms: Option<u64>,
    leases: Vec<oneshot::Receiver<()>>,
}

impl Slot {
    fn idle_since_ms(&self) -> Option<u64> {
        let leased = !self.leases.is_empty() && !sim_canary!("routed-call-loses-its-client");
        self.idle_since_ms.filter(|_| !leased)
    }

    fn poll_leases(&mut self, cx: &mut Context<'_>) -> bool {
        let before = self.leases.len();
        let mut leases = std::mem::take(&mut self.leases);
        leases.retain_mut(|lease| Pin::new(lease).poll(cx).is_pending());
        self.leases = leases;
        self.leases.len() != before
    }
}

enum Closing {
    No,
    Dropped,
    Asked(oneshot::Sender<()>),
}

enum Claim {
    Held,
    Full,
    Failed(Failure),
}

pub(crate) struct Client {
    net: Arc<dyn Net>,
    tls: Arc<TlsConfig>,
    config: Config,
    rng: Drbg,
    directory: Option<Box<dyn Directory>>,
    commands: mpsc::Receiver<Command>,
    fetching: Option<Fetching>,
    topology: Option<Arc<Topology>>,
    aged: Option<Arc<Topology>>,
    refresh_at_ms: u64,
    state_dir: PathBuf,
    kept: Kept,
    stored: Kept,
    loading: Option<Loading>,
    storing: Option<Storing>,
    blocked: Option<Failure>,
    gateways_failed: Vec<[u8; 32]>,
    slots: BTreeMap<u64, Slot>,
    waiting: Vec<Waiting>,
    wanted: BTreeSet<u64>,
    started: u64,
    expected: Option<Expected>,
    subscribers: Vec<mpsc::Sender<Event>>,
    timer: Option<(u64, BoxFuture<Result<(), NetError>>)>,
    closing: Closing,
}

impl Client {
    pub(crate) fn new(parts: Parts) -> Result<Client, Failure> {
        let mut seed = [0u8; 32];
        parts.net.fill_entropy(&mut seed).map_err(Failure::Net)?;
        let loading = parts.net.load(&parts.dirs.state_dir, kept::KEY);
        Ok(Client {
            net: parts.net,
            tls: parts.tls,
            config: parts.config,
            state_dir: parts.dirs.state_dir,
            rng: Drbg::new(&seed),
            directory: Some(parts.directory),
            commands: parts.commands,
            fetching: None,
            topology: None,
            aged: None,
            refresh_at_ms: 0,
            kept: Kept::default(),
            stored: Kept::default(),
            loading: Some(loading),
            storing: None,
            blocked: None,
            gateways_failed: Vec::new(),
            slots: BTreeMap::new(),
            waiting: Vec::new(),
            wanted: BTreeSet::new(),
            started: 0,
            expected: None,
            subscribers: Vec::new(),
            timer: None,
            closing: Closing::No,
        })
    }

    pub(crate) async fn run(mut self) {
        let closer = poll_fn(|cx| self.poll_turn(cx)).await;
        {
            let _dit = ecc_field::dit::Guard::set();
            self.fail_waiting(&Failure::Closed);
            self.slots.clear();
        }
        self.finish_storing().await;
        {
            let _dit = ecc_field::dit::Guard::set();
            drop(self);
        }
        if let Some(closer) = closer {
            let _ = closer.send(());
        }
    }

    fn poll_turn(&mut self, cx: &mut Context<'_>) -> Poll<Option<oneshot::Sender<()>>> {
        let _dit = ecc_field::dit::Guard::set();
        for _ in 0..PASSES_MAX {
            let mut progressed = self.poll_commands(cx);
            progressed |= self.poll_kept(cx);
            progressed |= self.poll_directory(cx);
            progressed |= self.poll_slots(cx);
            progressed |= self.serve_waiting();
            self.look_ahead();
            self.close_idle();
            progressed |= self.poll_timer(cx);
            match std::mem::replace(&mut self.closing, Closing::No) {
                Closing::No => {}
                Closing::Dropped => return Poll::Ready(None),
                Closing::Asked(reply) => return Poll::Ready(Some(reply)),
            }
            if !progressed {
                return Poll::Pending;
            }
        }
        cx.waker().wake_by_ref();
        Poll::Pending
    }

    fn poll_commands(&mut self, cx: &mut Context<'_>) -> bool {
        for turn in 0..COMMANDS_PER_PASS_MAX {
            match self.commands.poll_recv(cx) {
                Poll::Pending => return turn > 0,
                Poll::Ready(None) => {
                    self.closing = Closing::Dropped;
                    return true;
                }
                Poll::Ready(Some(command)) => self.command(command),
            }
        }
        true
    }

    fn command(&mut self, command: Command) {
        match command {
            Command::Bootstrap(isolation, reply) => self.wait(isolation, Waiter::Boot(reply)),
            Command::Route(route) => self.wait(route.isolation, Waiter::Route(route)),
            Command::Expect(expected) => {
                self.expected.get_or_insert(expected);
            }
            Command::Subscribe(subscriber) => {
                if self.subscribers.len() < SUBSCRIBERS_MAX {
                    self.subscribers.push(subscriber);
                }
            }
            Command::BootWaiting(reply) => drop(reply.send(self.blocked.clone())),
            Command::Close(reply) => self.closing = Closing::Asked(reply),
        }
    }

    fn wait(&mut self, isolation: u64, waiter: Waiter) {
        self.waiting.retain_mut(|held| !held.waiter.is_gone());
        if self.waiting.len() >= OPENS_MAX.min(BOOT_WAITERS_MAX) {
            return waiter.fail(Failure::Full("waiting requests"));
        }
        self.waiting.push(Waiting {
            isolation,
            since_ms: self.net.now_ms(),
            waiter,
        });
    }

    fn poll_kept(&mut self, cx: &mut Context<'_>) -> bool {
        if let Some(loading) = &mut self.loading {
            let Poll::Ready(loaded) = loading.as_mut().poll(cx) else {
                return false;
            };
            self.loading = None;
            let loaded = loaded.ok().flatten();
            let loaded = loaded.filter(|_| !sim_canary!("choices-forgotten"));
            let kept = loaded.and_then(|bytes| Kept::decode(&bytes));
            self.kept = kept.unwrap_or_default();
            self.stored = self.kept.clone();
            return true;
        }
        if self.storing.is_none() && self.kept != self.stored {
            self.stored = self.kept.clone();
            self.storing = Some(
                self.net
                    .store(&self.state_dir, kept::KEY, self.stored.encode()),
            );
        }
        let Some(storing) = &mut self.storing else {
            return false;
        };
        let stored = storing.as_mut().poll(cx).is_ready();
        if stored {
            self.storing = None;
        }
        stored
    }

    async fn finish_storing(&mut self) {
        let end_ms = self.net.now_ms().saturating_add(STORE_MS_MAX);
        let mut end = self.net.sleep_until_ms(end_ms);
        poll_fn(|cx| {
            // Bound: each pass finishes one of at most two stores.
            while self.poll_kept(cx) {}
            let late = end.as_mut().poll(cx).is_ready();
            if late || self.storing.is_none() {
                return Poll::Ready(());
            }
            Poll::Pending
        })
        .await;
    }

    fn poll_directory(&mut self, cx: &mut Context<'_>) -> bool {
        let due = self.refresh_at_ms <= self.net.now_ms();
        let wanted = !self.waiting.is_empty() || !self.slots.is_empty();
        if due
            && wanted
            && let Some(directory) = self.directory.take()
        {
            self.publish(&Event::Progress("directory".to_owned()));
            self.fetching = Some(directory.fetch());
        }
        let Some(fetching) = &mut self.fetching else {
            return false;
        };
        let Poll::Ready((directory, fetched)) = fetching.as_mut().poll(cx) else {
            return false;
        };
        self.fetching = None;
        self.directory = Some(directory);
        let now_ms = self.net.now_ms();
        self.refresh_at_ms = now_ms.saturating_add(REFRESH_MS);
        match fetched {
            Ok(Fetched { topology, aged, .. }) if aged => {
                self.refresh_at_ms = now_ms;
                self.aged = (!sim_canary!("link-waits-for-the-directory")).then_some(topology);
            }
            Ok(Fetched {
                topology, again_ms, ..
            }) => {
                self.aged = None;
                self.refresh_at_ms = now_ms.saturating_add(again_ms);
                for slot in self.slots.values() {
                    let command = tunnel::Command::Topology(Arc::clone(&topology));
                    let _ = slot.tunnel.try_send(&mut Some(command));
                }
                self.topology = Some(topology);
            }
            Err(failure) if self.topology.is_none() => {
                self.refresh_at_ms = 0;
                self.aged = None;
                self.slots.clear();
                self.publish(&Event::Blocked(failure.clone()));
                self.fail_waiting(&failure);
            }
            Err(failure) => self.publish(&Event::Blocked(failure)),
        }
        true
    }

    fn poll_slots(&mut self, cx: &mut Context<'_>) -> bool {
        let mut heard = Vec::new();
        let mut released = false;
        for (isolation, slot) in &mut self.slots {
            released |= slot.poll_leases(cx);
            for _ in 0..STATUS_MAX {
                match slot.status.poll_recv(cx) {
                    Poll::Pending => break,
                    Poll::Ready(None) => {
                        heard.push((*isolation, Status::Ended(Failure::Closed)));
                        break;
                    }
                    Poll::Ready(Some(status)) => heard.push((*isolation, status)),
                }
            }
        }
        let progressed = released || !heard.is_empty();
        for (isolation, status) in heard {
            self.on_status(isolation, status);
        }
        progressed
    }

    fn on_status(&mut self, isolation: u64, status: Status) {
        let now_ms = self.net.now_ms();
        let Some(slot) = self.slots.get_mut(&isolation) else {
            return;
        };
        match status {
            Status::Progress(step) => self.publish(&Event::Progress(step.to_owned())),
            Status::Ready => {
                slot.ready = true;
                self.gateways_failed.clear();
                self.publish(&Event::Ready);
            }
            Status::Rebooting => slot.ready = false,
            Status::Busy => slot.idle_since_ms = None,
            Status::Idle => slot.idle_since_ms = Some(now_ms),
            Status::ExitFailed(exit) => {
                self.kept.avoid(exit, self.net.unix_time_s());
                let detail = "the last exit failed and another is being tried";
                self.blocked = Some(Failure::nym(Kind::ExitUnavailable, detail));
            }
            Status::Ended(failure) => self.tunnel_ended(isolation, &failure),
        }
    }

    fn tunnel_ended(&mut self, isolation: u64, failure: &Failure) {
        self.slots.remove(&isolation);
        if self.aged.take().is_some() {
            return;
        }
        let gateway_failed = matches!(
            failure.kind(),
            Some(Kind::GatewayUnavailable | Kind::GatewayIdentity | Kind::CredentialsRequired)
        );
        if gateway_failed
            && !sim_canary!("failed-gateway-kept")
            && let Some(gateway) = self.kept.gateway.take()
        {
            self.gateways_failed.push(gateway);
            self.blocked = Some(failure.clone());
            if self.gateways_failed.len() < GATEWAYS_TRIED_MAX {
                return;
            }
            self.gateways_failed.clear();
        }
        self.publish(&Event::Blocked(failure.clone()));
        let (failed, kept) = std::mem::take(&mut self.waiting)
            .into_iter()
            .partition(|held: &Waiting| held.isolation == isolation);
        self.waiting = kept;
        for held in failed {
            held.waiter.fail(failure.clone());
        }
    }

    fn serve_waiting(&mut self) -> bool {
        if self.loading.is_some() || !self.may_start() {
            return false;
        }
        let now_ms = self.net.now_ms();
        let started = self.started;
        self.wanted = self.waiting.iter().map(|held| held.isolation).collect();
        let yielding = self.yielding(now_ms);
        if let Some(key) = yielding {
            self.wanted.remove(&key);
        }
        for held in std::mem::take(&mut self.waiting) {
            if yielding == Some(held.isolation) && self.slots.contains_key(&held.isolation) {
                self.waiting.push(held);
                continue;
            }
            match self.claim(held.isolation, held.waiter.host()) {
                Claim::Held => match self.slots.get_mut(&held.isolation) {
                    Some(slot) if slot.ready => {
                        held.waiter.serve(slot, now_ms);
                        if slot.used_since_ms.is_some() {
                            self.expected = None;
                        }
                    }
                    _ => self.waiting.push(held),
                },
                Claim::Full if now_ms.saturating_sub(held.since_ms) < LIMIT_WAIT_MS => {
                    self.waiting.push(held);
                }
                Claim::Full => {
                    let detail = format!("{} clients are busy", self.config.clients_max);
                    held.waiter.fail(Failure::nym(Kind::ClientLimit, detail));
                }
                Claim::Failed(failure) => {
                    self.gateways_failed.clear();
                    self.publish(&Event::Blocked(failure.clone()));
                    held.waiter.fail(failure);
                }
            }
        }
        self.started != started
    }

    fn may_start(&self) -> bool {
        let aged = self.aged.as_ref().zip(self.kept.gateway);
        self.topology.is_some()
            || aged.is_some_and(|(aged, gateway)| aged.gateway(&gateway).is_ok())
    }

    fn yielding(&self, now_ms: u64) -> Option<u64> {
        if self.slots.len() < self.config.clients_max || sim_canary!("busy-key-keeps-its-client") {
            return None;
        }
        let turn = TURN_MS..TURN_MS + TURN_DRAIN_MS_MAX;
        let mut outside = self.waiting.iter().filter(|held| {
            let waited = now_ms.saturating_sub(held.since_ms);
            turn.contains(&waited) && !self.slots.contains_key(&held.isolation)
        });
        outside.next()?;
        let used = self.slots.iter();
        let used = used.filter_map(|(key, slot)| Some((slot.used_since_ms?, *key)));
        let (since, key) = used.min()?;
        (now_ms.saturating_sub(since) >= TURN_MS).then_some(key)
    }

    fn turn_ends_ms(&self, now_ms: u64) -> Option<u64> {
        let calls = self.waiting.iter().map(|held| held.since_ms);
        let calls = calls.flat_map(|since| [since + TURN_MS, since + TURN_MS + TURN_DRAIN_MS_MAX]);
        let used = self.slots.values().filter_map(|slot| slot.used_since_ms);
        let used = used.map(|since| since + TURN_MS);
        let used = used.filter(|_| !self.waiting.is_empty());
        calls.chain(used).filter(|at| *at > now_ms).min()
    }

    fn look_ahead(&mut self) {
        if self.expected.is_none() || sim_canary!("boot-ignores-the-waiting-call") {
            return;
        }
        let waiting = &self.waiting;
        let booted = self.slots.iter_mut().find(|(key, slot)| {
            let mut calls = waiting.iter().filter(|held| held.isolation == **key);
            let called = calls.any(|held| matches!(held.waiter, Waiter::Route(_)));
            slot.used_since_ms.is_none() && slot.kept_for.is_none() && !called
        });
        let Some((_, slot)) = booted else {
            return;
        };
        if let Some(Expected { isolation, host }) = self.expected.take() {
            slot.kept_for = Some(isolation);
            let resolve = tunnel::Command::Resolve { host, reply: None };
            let _ = slot.tunnel.try_send(&mut Some(resolve));
        }
    }

    fn claim(&mut self, isolation: u64, host: Option<&str>) -> Claim {
        if self.slots.contains_key(&isolation) {
            return Claim::Held;
        }
        let unused = self.slots.iter().find(|(_, slot)| {
            let free = slot.kept_for.is_none_or(|key| key == isolation);
            slot.used_since_ms.is_none()
                && (free || sim_canary!("looked-up-client-goes-to-any-key"))
        });
        if let Some(from) = unused.map(|(from, _)| *from)
            && !self.wanted.contains(&from)
            && let Some(slot) = self.slots.remove(&from)
        {
            self.slots.insert(isolation, slot);
            return Claim::Held;
        }
        if self.slots.len() >= self.config.clients_max {
            let idle = self.slots.iter();
            let evicts_busy = sim_canary!("busy-client-evicted");
            let evicts_wanted = sim_canary!("booting-client-evicted");
            let idle = idle.filter(|(key, _)| evicts_wanted || !self.wanted.contains(key));
            let idle = idle.filter_map(|(key, slot)| {
                let since = slot.idle_since_ms().or(evicts_busy.then_some(0));
                Some((since?, *key))
            });
            let Some((_, longest)) = idle.min() else {
                return Claim::Full;
            };
            self.slots.remove(&longest);
        }
        match self.start_tunnel(host) {
            Ok(slot) => {
                self.started += 1;
                self.slots.insert(isolation, slot);
                Claim::Held
            }
            Err(failure) => Claim::Failed(failure),
        }
    }

    fn start_tunnel(&mut self, host: Option<&str>) -> Result<Slot, Failure> {
        let aged = self.topology.is_none();
        let topology = self.topology.clone().or_else(|| self.aged.clone());
        let topology = topology.ok_or(Failure::Closed)?;
        let gateway = self.pick_gateway(&topology)?;
        let host = host.filter(|_| !sim_canary!("probe-ignores-host"));
        let (commands_in, commands) = mpsc::channel(MAILBOX_MAX);
        let (status_in, status) = mpsc::channel(STATUS_MAX);
        let (alive, stopped) = oneshot::channel();
        let actor = Actor::new(tunnel::Parts {
            net: Arc::clone(&self.net),
            tls: Arc::clone(&self.tls),
            topology,
            aged,
            gateway,
            cover: self.config.cover,
            avoid: self.kept.avoided(self.net.unix_time_s()),
            probe: host.unwrap_or(PROBE_HOST).to_owned(),
            commands,
            status: status_in,
            stopped,
        })?;
        self.net
            .spawn(Box::pin(actor.run()))
            .map_err(Failure::Net)?;
        Ok(Slot {
            tunnel: commands_in,
            status,
            _alive: alive,
            used_since_ms: None,
            kept_for: None,
            ready: false,
            idle_since_ms: Some(self.net.now_ms()),
            leases: Vec::new(),
        })
    }

    fn pick_gateway(&mut self, topology: &Topology) -> Result<[u8; 32], Failure> {
        if let Some(gateway) = self.kept.gateway
            && topology.gateway(&gateway).is_ok()
        {
            return Ok(gateway);
        }
        let open: Vec<_> = topology
            .gateways
            .iter()
            .filter(|gateway| gateway.entry.is_some())
            .filter(|gateway| !self.gateways_failed.contains(&gateway.identity))
            .collect();
        if open.is_empty() {
            let detail = "the directory lists no usable gateway";
            return Err(Failure::nym(Kind::GatewayUnavailable, detail));
        }
        let picked = open.get(self.rng.index(open.len()));
        let picked = picked.map(|gateway| gateway.identity);
        self.kept.gateway = picked;
        picked.ok_or(Failure::Closed)
    }

    fn close_idle(&mut self) {
        let now_ms = self.net.now_ms();
        self.slots.retain(|_, slot| {
            let idle = slot.idle_since_ms().unwrap_or(now_ms);
            now_ms.saturating_sub(idle) < IDLE_CLOSE_MS || sim_canary!("idle-client-kept")
        });
    }

    fn poll_timer(&mut self, cx: &mut Context<'_>) -> bool {
        let idle = self.slots.values().filter_map(Slot::idle_since_ms);
        let idle = idle.map(|since| since.saturating_add(IDLE_CLOSE_MS));
        let waits = self.waiting.iter();
        let waits = waits.map(|held| held.since_ms.saturating_add(LIMIT_WAIT_MS));
        let now_ms = self.net.now_ms();
        let refresh =
            (!self.slots.is_empty() && self.fetching.is_none()).then_some(self.refresh_at_ms);
        let due = idle
            .chain(waits.filter(|at| *at > now_ms))
            .chain(refresh)
            .chain(self.turn_ends_ms(now_ms))
            .min();
        let Some(due) = due else {
            self.timer = None;
            return false;
        };
        let timer = match &mut self.timer {
            Some((at, timer)) if *at == due => timer,
            slot => &mut slot.insert((due, self.net.sleep_until_ms(due))).1,
        };
        match timer.as_mut().poll(cx) {
            Poll::Pending => false,
            Poll::Ready(fired) => {
                self.timer = None;
                if fired.is_err() {
                    self.closing = Closing::Dropped;
                }
                true
            }
        }
    }

    fn publish(&mut self, event: &Event) {
        match event {
            Event::Progress(_) => {}
            Event::Ready => self.blocked = None,
            Event::Blocked(failure) => self.blocked = Some(failure.clone()),
        }
        self.subscribers.retain(|subscriber| {
            let sent = subscriber.try_send(&mut Some(event.clone()));
            !matches!(sent, Poll::Ready(Err(_)))
        });
    }

    fn fail_waiting(&mut self, failure: &Failure) {
        for held in std::mem::take(&mut self.waiting) {
            held.waiter.fail(failure.clone());
        }
    }
}

const PROBE_HOST: &str = "cloudflare.com";

impl Waiter {
    fn host(&self) -> Option<&str> {
        match self {
            Waiter::Boot(_) => None,
            Waiter::Route(route) => route.host.as_deref(),
        }
    }

    fn fail(self, failure: Failure) {
        match self {
            Waiter::Boot(reply) => drop(reply.send(Err(failure))),
            Waiter::Route(route) => drop(route.reply.send(Err(failure))),
        }
    }

    fn serve(self, slot: &mut Slot, now_ms: u64) {
        match self {
            Waiter::Boot(reply) => drop(reply.send(Ok(()))),
            Waiter::Route(route) => {
                if slot.leases.len() >= OPENS_MAX {
                    let full = Failure::Full("calls that open a stream");
                    return drop(route.reply.send(Err(full)));
                }
                slot.used_since_ms.get_or_insert(now_ms);
                slot.idle_since_ms = slot.idle_since_ms.map(|_| now_ms);
                let (lease, held) = oneshot::channel();
                slot.leases.push(held);
                let tunnel = slot.tunnel.clone();
                drop(route.reply.send(Ok(Routed { tunnel, lease })));
            }
        }
    }

    fn is_gone(&mut self) -> bool {
        let mut cx = Context::from_waker(std::task::Waker::noop());
        match self {
            Waiter::Boot(reply) => reply.poll_canceled(&mut cx).is_ready(),
            Waiter::Route(route) => route.reply.poll_canceled(&mut cx).is_ready(),
        }
    }
}
