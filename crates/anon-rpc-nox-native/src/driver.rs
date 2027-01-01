use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_nox::client::{Answer, Client, Handle, Purpose, Request};
use anon_rpc_nox::directory::{Directory, USABLE_S};
use anon_rpc_nox::kind::{Error, Kind};
use anon_rpc_nox::rng::{Drbg, SEED_LEN};
use anon_rpc_nox::topology::LAYER_EXIT;
use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, Net, NetError};

use crate::bounds::{
    BOOT_WAITERS_MAX, CLOSE_MS_MAX, CREDITS_QUEUED_MAX, FAILED_EXITS_MAX, JOBS_MAX,
    LANES_PER_ENTRY, OPENS_WAITING_MAX, READ_BYTES, REFRESH_RETRY_MS, REFRESH_S, REST_MS_MAX,
    STREAM_CHUNKS_MAX, STREAMS_MAX, SUBSCRIBERS_MAX, WRITE_CREDIT,
};
use crate::config::Config;
use crate::event::Event;
use crate::failure::Failure;
use crate::handle::Command;
use crate::storage::Storage;
use crate::stream::{Chunk, NoxStream, Parts as StreamParts};
use crate::transport::{Delivered, Transport};

const TURNS_MAX: usize = 64;

pub(crate) struct Parts {
    pub net: Arc<dyn Net>,
    pub config: Config,
    pub storage: Storage,
    pub seed: [u8; SEED_LEN],
    pub commands: mpsc::Receiver<Command>,
}

struct Booted {
    result: Result<Directory, Error>,
    source: Source,
    failed_exits: Vec<[u8; 20]>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Fetched,
    Release,
    Stored,
}

enum Boot {
    Idle,
    Fetching,
    Ready,
    Failed(Failure),
}

struct Peer {
    isolation: u64,
    generation: u64,
    client: Client,
}

struct Slot {
    id: u64,
    isolation: u64,
    handle: Handle,
    inbound: mpsc::Sender<Chunk>,
    credits: mpsc::Sender<usize>,
    alive: oneshot::Receiver<()>,
    queued: Vec<u8>,
    held: Option<Chunk>,
    credit_held: Option<usize>,
    last_writable: usize,
    shutdown: bool,
    ended: bool,
    rested_ms: Option<u64>,
}

impl Slot {
    fn release(&self) {
        let idle = self.rested_ms.is_some() && !sim_canary!("released-stream-reads-as-ended");
        let last = if idle {
            Chunk::Released
        } else {
            Chunk::End(None)
        };
        let _ = self.inbound.try_send(&mut Some(last));
    }
}

struct Waiting {
    isolation: u64,
    host: String,
    port: u16,
    mailbox: mpsc::Sender<Command>,
    reply: oneshot::Sender<Result<NoxStream, Failure>>,
    deadline_ms: u64,
}

struct Job<C> {
    isolation: u64,
    claim: bool,
    tokens: Vec<u64>,
    host: String,
    future: BoxFuture<(Option<C>, Vec<Delivered>)>,
}

struct Lane<C> {
    isolation: u64,
    host: String,
    conn: C,
}

pub(crate) struct Driver<T: Transport> {
    net: Arc<dyn Net>,
    config: Config,
    storage: Storage,
    rng: Drbg,
    commands: mpsc::Receiver<Command>,
    transport: T,
    boot: Boot,
    fetch: Option<BoxFuture<Booted>>,
    early: Option<oneshot::Receiver<Directory>>,
    directory: Option<Directory>,
    generation: u64,
    retry_at_ms: u64,
    recovered: bool,
    refresh_failed: Option<Failure>,
    boot_waiters: Vec<oneshot::Sender<Result<(), Failure>>>,
    subscribers: Vec<mpsc::Sender<Event>>,
    peers: Vec<Peer>,
    slots: Vec<Slot>,
    waiting: Vec<Waiting>,
    jobs: Vec<Job<T::Conn>>,
    pool: Vec<Lane<T::Conn>>,
    failed_exits: Vec<[u8; 20]>,
    next_stream: u64,
    timer: Option<(u64, BoxFuture<Result<(), NetError>>)>,
    closers: Vec<oneshot::Sender<()>>,
    closed: bool,
    closing_until: Option<u64>,
}

fn offer(subscriber: &mpsc::Sender<Event>, event: Event) -> bool {
    !matches!(subscriber.try_send(&mut Some(event)), Poll::Ready(Err(_)))
}

fn answer(delivered: &Delivered) -> Answer<'_> {
    match delivered {
        Delivered::Accepted => Answer::Accepted,
        Delivered::Batch(body) => Answer::Batch(body),
        Delivered::Empty => Answer::Empty,
        Delivered::Busy(body) => Answer::Busy(body),
        Delivered::Refused => Answer::Refused,
        Delivered::Unreachable => Answer::Unreachable,
    }
}

impl<T: Transport> Driver<T> {
    pub(crate) fn new(parts: Parts, transport: T) -> Driver<T> {
        Driver {
            net: parts.net,
            config: parts.config,
            storage: parts.storage,
            rng: Drbg::new(&parts.seed),
            commands: parts.commands,
            transport,
            boot: Boot::Idle,
            fetch: None,
            early: None,
            directory: None,
            generation: 0,
            retry_at_ms: 0,
            recovered: false,
            refresh_failed: None,
            boot_waiters: Vec::new(),
            subscribers: Vec::new(),
            peers: Vec::new(),
            slots: Vec::new(),
            waiting: Vec::new(),
            jobs: Vec::new(),
            pool: Vec::new(),
            failed_exits: Vec::new(),
            next_stream: 1,
            timer: None,
            closers: Vec::new(),
            closed: false,
            closing_until: None,
        }
    }

    pub(crate) async fn run(mut self) {
        std::future::poll_fn(|cx| self.poll(cx)).await;
        let _dit = ecc_field::dit::Guard::set();
        for slot in &mut self.slots {
            slot.release();
        }
        let closers = std::mem::take(&mut self.closers);
        drop(self);
        for closer in closers {
            let _ = closer.send(());
        }
    }

    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<()> {
        let _dit = ecc_field::dit::Guard::set();
        #[cfg(feature = "sim")]
        crate::sim::polled();
        // Bound: at most `TURNS_MAX` turns, then the driver wakes itself to yield.
        for turn in 0..=TURNS_MAX {
            let mut busy = self.poll_commands(cx);
            if self.closed {
                return Poll::Ready(());
            }
            if self.closing_done() {
                return Poll::Ready(());
            }
            busy |= self.poll_boot(cx);
            busy |= self.poll_jobs(cx);
            busy |= self.pump(cx);
            self.serve_waiting();
            if !busy {
                break;
            }
            if turn == TURNS_MAX {
                cx.waker().wake_by_ref();
                return Poll::Pending;
            }
        }
        self.arm_timer(cx);
        Poll::Pending
    }

    fn emit(&mut self, event: &Event) {
        self.subscribers
            .retain(|subscriber| offer(subscriber, event.clone()));
    }

    fn arm_timer(&mut self, cx: &mut Context<'_>) {
        let now = self.net.now_ms();
        let next = self
            .peers
            .iter()
            .filter_map(|peer| peer.client.deadline())
            .chain(self.waiting.iter().map(|waiting| waiting.deadline_ms))
            .chain(self.closing_until)
            .chain(self.slots.iter().filter_map(rest_ends_ms))
            .min();
        let Some(next) = next.map(|at| at.max(now + 1)) else {
            self.timer = None;
            return;
        };
        if self.timer.as_ref().is_none_or(|(at, _)| *at != next) {
            self.timer = Some((next, self.net.sleep_until_ms(next)));
        }
        if let Some((_, timer)) = &mut self.timer
            && timer.as_mut().poll(cx).is_ready()
        {
            self.timer = None;
            cx.waker().wake_by_ref();
        }
    }
}

impl<T: Transport> Driver<T> {
    fn poll_commands(&mut self, cx: &mut Context<'_>) -> bool {
        let mut busy = false;
        // Bound: the mailbox holds at most `MAILBOX_MAX` commands, and `TURNS_MAX` turns read it.
        for _ in 0..crate::bounds::MAILBOX_MAX {
            match self.commands.poll_recv(cx) {
                Poll::Ready(Some(command)) => {
                    busy = true;
                    self.command(command);
                    if self.closed {
                        return true;
                    }
                }
                Poll::Ready(None) => {
                    self.closed = true;
                    return true;
                }
                Poll::Pending => break,
            }
        }
        busy
    }

    fn command(&mut self, command: Command) {
        match command {
            Command::Bootstrap(reply) => self.bootstrap(reply),
            Command::Subscribe(subscriber) => {
                if self.subscribers.len() < SUBSCRIBERS_MAX {
                    self.subscribers.push(subscriber);
                }
            }
            Command::Open {
                isolation,
                host,
                port,
                mailbox,
                reply,
            } => {
                let deadline_ms = self.net.now_ms() + self.config.client_wait_ms;
                let waiting = Waiting {
                    isolation,
                    host,
                    port,
                    mailbox,
                    reply,
                    deadline_ms,
                };
                self.freshen(true);
                self.open_or_wait(waiting);
            }
            Command::Write { stream, bytes } => {
                if let Some(slot) = self.slots.iter_mut().find(|slot| slot.id == stream) {
                    slot.queued.extend_from_slice(&bytes);
                    slot.rested_ms = None;
                }
            }
            Command::Rest { stream } => {
                let now = self.net.now_ms();
                if let Some(slot) = self.slots.iter_mut().find(|slot| slot.id == stream)
                    && !sim_canary!("resting-stream-stays-busy")
                {
                    slot.rested_ms = Some(now);
                }
            }
            Command::Shutdown { stream } => {
                if let Some(slot) = self.slots.iter_mut().find(|slot| slot.id == stream) {
                    slot.shutdown = true;
                }
            }
            Command::Recover(reply) => self.recover(reply),
            Command::BootWaiting(reply) => {
                let blocked = match &self.boot {
                    Boot::Failed(failure) => Some(failure.clone()),
                    _ => None,
                };
                let _ = reply.send(blocked);
            }
            Command::Close(reply) => {
                self.closers.push(reply);
                self.begin_close();
            }
        }
    }

    fn bootstrap(&mut self, reply: oneshot::Sender<Result<(), Failure>>) {
        self.freshen(false);
        if let Boot::Ready = &self.boot {
            drop(reply.send(Ok(())));
        } else if self.boot_waiters.len() < BOOT_WAITERS_MAX {
            self.boot_waiters.push(reply);
        } else if !sim_canary!("full-boot-waiters-read-closed") {
            drop(reply.send(Err(Failure::Full("bootstrap waiters"))));
        }
    }

    fn recover(&mut self, reply: oneshot::Sender<Option<Vec<String>>>) {
        let removed = Some(self.storage.clear());
        self.failed_exits.clear();
        self.boot = Boot::Idle;
        self.fetch = None;
        self.early = None;
        self.recovered = true;
        self.directory = None;
        self.refresh_failed = None;
        self.retry_at_ms = 0;
        self.peers.retain(|peer| !peer.client.idle());
        let stranded = !self.waiting.is_empty() || !self.boot_waiters.is_empty();
        if stranded && !sim_canary!("recover-strands-waiters") {
            self.freshen(false);
        }
        let _ = reply.send(removed);
    }

    fn start_fetch(&mut self) -> bool {
        if self.closing_until.is_some() {
            return false;
        }
        if self.fetch.is_some() {
            return true;
        }
        self.emit(&Event::Progress(String::from(
            "fetching the Nox demo network directory",
        )));
        let storage = self.storage.clone();
        let first = self.directory.is_none() && !self.recovered;
        let cache = first && !sim_canary!("restart-waits-for-the-directory");
        let (sender, early) = oneshot::channel();
        let sender = first.then_some(sender);
        self.early = first.then_some(early);
        let fetching = self.transport.directory(sender);
        self.fetch = Some(Box::pin(async move {
            let kept = storage.kept().await;
            let (result, source) = match kept.directory {
                Some(verified) if cache => (Ok(verified), Source::Stored),
                _ => (fetching.await, Source::Fetched),
            };
            Booted {
                result,
                source,
                failed_exits: kept.failed_exits,
            }
        }));
        true
    }

    fn age_s(&self) -> Option<u64> {
        let directory = self.directory.as_ref()?;
        Some(
            self.net
                .unix_time_s()
                .saturating_sub(directory.verified_unix),
        )
    }

    fn freshen(&mut self, spaced: bool) {
        let now = self.net.now_ms();
        let age = self.age_s();
        let due = !spaced || now >= self.retry_at_ms;
        let expired = age.is_none_or(|age| age > USABLE_S);
        if matches!(self.boot, Boot::Ready) && expired && !sim_canary!("directory-used-past-usable")
        {
            self.boot = match &self.refresh_failed {
                Some(failure) if !due && self.fetch.is_none() => Boot::Failed(failure.clone()),
                _ => Boot::Idle,
            };
        }
        match &self.boot {
            Boot::Ready => {
                let stale = age.is_some_and(|age| age > REFRESH_S);
                let spaced_out = now >= self.retry_at_ms || sim_canary!("refresh-retries-at-once");
                if stale && spaced_out {
                    self.start_fetch();
                }
            }
            Boot::Idle => {
                if self.start_fetch() {
                    self.boot = Boot::Fetching;
                }
            }
            Boot::Failed(_) => {
                if due && self.start_fetch() {
                    self.boot = Boot::Fetching;
                }
            }
            Boot::Fetching => {}
        }
    }

    fn poll_boot(&mut self, cx: &mut Context<'_>) -> bool {
        let Some(future) = &mut self.fetch else {
            return false;
        };
        let Poll::Ready(booted) = future.as_mut().poll(cx) else {
            return self.poll_early(cx);
        };
        self.fetch = None;
        self.early = None;
        for exit in booted.failed_exits {
            if !self.failed_exits.contains(&exit) && self.failed_exits.len() < FAILED_EXITS_MAX {
                self.failed_exits.push(exit);
            }
        }
        self.booted(booted.result, booted.source);
        true
    }

    fn poll_early(&mut self, cx: &mut Context<'_>) -> bool {
        let Some(early) = &mut self.early else {
            return false;
        };
        let Poll::Ready(directory) = Pin::new(early).poll(cx) else {
            return false;
        };
        self.early = None;
        let Ok(directory) = directory else {
            return false;
        };
        if matches!(self.boot, Boot::Fetching) && !sim_canary!("first-start-waits-for-the-seed") {
            self.booted(Ok(directory), Source::Release);
        }
        true
    }

    fn booted(&mut self, result: Result<Directory, Error>, source: Source) {
        let refreshing = matches!(self.boot, Boot::Ready);
        match result {
            Ok(directory) => {
                if source == Source::Fetched {
                    self.storage.save_directory(&directory);
                }
                let eligible = directory.nodes.iter().filter(|node| node.eligible).count();
                self.emit(&Event::Directory {
                    block: directory.block,
                    eligible,
                    from_cache: source == Source::Stored,
                });
                let same = self
                    .directory
                    .as_ref()
                    .is_some_and(|before| before.routes_as(&directory));
                self.directory = Some(directory);
                if !same {
                    self.generation += 1;
                }
                self.retry_at_ms = 0;
                self.refresh_failed = None;
                if !refreshing {
                    self.emit(&Event::Ready);
                }
                self.boot = Boot::Ready;
                for waiter in self.boot_waiters.drain(..) {
                    let _ = waiter.send(Ok(()));
                }
                if source == Source::Stored && !sim_canary!("stored-directory-never-refreshes") {
                    self.freshen(true);
                }
            }
            Err(error) => {
                let failure = Failure::from(error);
                self.retry_at_ms = self.net.now_ms() + REFRESH_RETRY_MS;
                if refreshing {
                    self.emit(&Event::Progress(format!(
                        "the Nox demo network directory did not refresh: {failure}"
                    )));
                    self.refresh_failed = Some(failure);
                    return;
                }
                self.emit(&Event::Blocked(failure.clone()));
                for waiter in self.boot_waiters.drain(..) {
                    let _ = waiter.send(Err(failure.clone()));
                }
                for waiting in self.waiting.drain(..) {
                    let _ = waiting.reply.send(Err(failure.clone()));
                }
                self.boot = Boot::Failed(failure);
            }
        }
    }
}

impl<T: Transport> Driver<T> {
    fn open_or_wait(&mut self, waiting: Waiting) {
        if let Boot::Failed(failure) = &self.boot {
            let _ = waiting.reply.send(Err(failure.clone()));
            return;
        }
        if !matches!(self.boot, Boot::Ready) || !self.has_room(waiting.isolation) {
            if self.waiting.len() >= OPENS_WAITING_MAX {
                let _ = waiting.reply.send(Err(Failure::Full("waiting opens")));
                return;
            }
            self.waiting.push(waiting);
            return;
        }
        self.open(waiting);
    }

    fn has_room(&self, isolation: u64) -> bool {
        if sim_canary!("full-client-refuses-opens") {
            return true;
        }
        if self.slots.len() >= STREAMS_MAX && self.longest_resting(None).is_none() {
            return false;
        }
        match self.peers.iter().find(|peer| peer.isolation == isolation) {
            Some(peer) => peer.client.has_room() || self.longest_resting(Some(isolation)).is_some(),
            None => self.peers.len() < self.config.clients() || self.idlest().is_some(),
        }
    }

    fn longest_resting(&self, isolation: Option<u64>) -> Option<usize> {
        self.slots
            .iter()
            .enumerate()
            .filter(|(_, slot)| isolation.is_none_or(|isolation| slot.isolation == isolation))
            .filter_map(|(at, slot)| Some((slot.rested_ms?, at)))
            .min()
            .map(|(_, at)| at)
    }

    fn make_room(&mut self, isolation: u64) {
        let full = self
            .peers
            .iter()
            .any(|peer| peer.isolation == isolation && !peer.client.has_room());
        if full && let Some(at) = self.longest_resting(Some(isolation)) {
            self.end_slot(at);
        }
        if self.slots.len() >= STREAMS_MAX
            && let Some(at) = self.longest_resting(None)
        {
            self.end_slot(at);
        }
    }

    fn end_slot(&mut self, at: usize) {
        let slot = self.slots.swap_remove(at);
        slot.release();
        let now = self.net.now_ms();
        let peer = self
            .peers
            .iter_mut()
            .find(|peer| peer.isolation == slot.isolation);
        if let Some(peer) = peer {
            peer.client.release(slot.handle, now);
        }
    }

    fn retire(&mut self, at: usize) {
        let Some(isolation) = self.peers.get(at).map(|peer| peer.isolation) else {
            return;
        };
        // Bound: each turn ends one of at most `STREAMS_MAX` streams.
        while let Some(slot) = self
            .slots
            .iter()
            .position(|slot| slot.isolation == isolation)
        {
            self.end_slot(slot);
        }
        self.send_requests(at, self.net.now_ms());
        self.peers.swap_remove(at);
        self.pool.retain(|lane| lane.isolation != isolation);
    }

    fn is_resting(&self, isolation: u64) -> bool {
        self.slots
            .iter()
            .filter(|slot| slot.isolation == isolation)
            .all(|slot| slot.rested_ms.is_some())
    }

    fn idlest(&self) -> Option<usize> {
        self.peers
            .iter()
            .enumerate()
            .filter(|(_, peer)| {
                sim_canary!("busy-client-evicted") || self.is_resting(peer.isolation)
            })
            .min_by_key(|(_, peer)| peer.client.last_active_ms())
            .map(|(at, _)| at)
    }

    fn peer(&mut self, isolation: u64) -> Result<usize, Failure> {
        if let Some(at) = self
            .peers
            .iter()
            .position(|peer| peer.isolation == isolation)
        {
            let stale = self.peers.get(at).is_some_and(|peer| {
                peer.generation != self.generation && self.is_resting(isolation)
            });
            if !stale || sim_canary!("refresh-keeps-stale-client") {
                return Ok(at);
            }
            self.retire(at);
        }
        if self.peers.len() >= self.config.clients() {
            let idlest = self.idlest().ok_or(Failure::nox(
                Kind::ClientLimit,
                "every Nox demo network client is busy",
            ))?;
            self.retire(idlest);
        }
        let directory = self.directory.as_ref().ok_or(Failure::nox(
            Kind::DirectoryUnavailable,
            "the directory is not ready",
        ))?;
        let seed: [u8; SEED_LEN] = self.rng.array();
        let exits = directory
            .nodes
            .iter()
            .filter(|node| node.member.layer == LAYER_EXIT)
            .count();
        if sim_canary!("avoided-exits-lost") && self.failed_exits.len() >= exits {
            return Err(Failure::nox(Kind::ExitUnavailable, "every exit has failed"));
        }
        let mut client = Client::new(directory, &seed, self.net.now_ms())?;
        match &self.config.only_exit {
            Some(only) => client.pin_exit(only)?,
            None => client.avoid_exits(&self.failed_exits),
        }
        self.peers.push(Peer {
            isolation,
            generation: self.generation,
            client,
        });
        Ok(self.peers.len() - 1)
    }

    fn open(&mut self, waiting: Waiting) {
        self.make_room(waiting.isolation);
        if self.slots.len() >= STREAMS_MAX {
            let _ = waiting.reply.send(Err(Failure::Full("streams")));
            return;
        }
        let opened = self.peer(waiting.isolation).and_then(|at| {
            let now = self.net.now_ms();
            let peer = self.peers.get_mut(at).ok_or(Failure::Closed)?;
            peer.client
                .open(&waiting.host, waiting.port, now)
                .map_err(Failure::from)
        });
        let handle = match opened {
            Ok(handle) => handle,
            Err(failure) => {
                let _ = waiting.reply.send(Err(failure));
                return;
            }
        };
        let id = self.next_stream;
        self.next_stream += 1;
        let (inbound, inbound_rx) = mpsc::channel(STREAM_CHUNKS_MAX);
        let (credits, credits_rx) = mpsc::channel(CREDITS_QUEUED_MAX);
        let (alive, alive_rx) = oneshot::channel();
        let stream = NoxStream::new(StreamParts {
            id,
            mailbox: waiting.mailbox,
            inbound: inbound_rx,
            credits: credits_rx,
            credit: WRITE_CREDIT,
            alive,
        });
        self.slots.push(Slot {
            id,
            isolation: waiting.isolation,
            handle,
            inbound,
            credits,
            alive: alive_rx,
            queued: Vec::new(),
            held: None,
            credit_held: None,
            last_writable: WRITE_CREDIT,
            shutdown: false,
            ended: false,
            rested_ms: None,
        });
        if let Err(Ok(stream)) = waiting.reply.send(Ok(stream)) {
            drop(stream);
        }
    }

    fn serve_waiting(&mut self) {
        let now = self.net.now_ms();
        if !matches!(self.boot, Boot::Ready) {
            if !sim_canary!("waiting-open-outlives-deadline") {
                self.expire_waiting(now);
            }
            return;
        }
        let mut at = 0;
        // Bound: each turn opens, refuses or skips one of at most `OPENS_WAITING_MAX` opens.
        while let Some(&Waiting {
            isolation,
            deadline_ms,
            ..
        }) = self.waiting.get(at)
        {
            if self.has_room(isolation) {
                let waiting = self.waiting.remove(at);
                self.open(waiting);
            } else if now >= deadline_ms {
                let waiting = self.waiting.remove(at);
                let failure = Failure::nox(
                    Kind::ClientLimit,
                    "every Nox demo network client stayed busy",
                );
                let _ = waiting.reply.send(Err(failure));
            } else {
                at += 1;
            }
        }
    }
}

impl<T: Transport> Driver<T> {
    fn expire_waiting(&mut self, now: u64) {
        let mut at = 0;
        // Bound: each turn refuses or skips one of at most `OPENS_WAITING_MAX` opens.
        while let Some(waiting) = self.waiting.get(at) {
            if now < waiting.deadline_ms {
                at += 1;
                continue;
            }
            let waiting = self.waiting.swap_remove(at);
            let failure = Failure::nox(
                Kind::DirectoryUnavailable,
                "the Nox demo network directory did not arrive in time",
            );
            let _ = waiting.reply.send(Err(failure));
        }
    }

    fn poll_jobs(&mut self, cx: &mut Context<'_>) -> bool {
        let mut busy = false;
        let mut at = 0;
        // Bound: each turn finishes or skips one of at most `JOBS_MAX` jobs.
        while let Some(job) = self.jobs.get_mut(at) {
            let Poll::Ready((conn, delivered)) = job.future.as_mut().poll(cx) else {
                at += 1;
                continue;
            };
            let job = self.jobs.swap_remove(at);
            busy = true;
            if let Some(conn) = conn {
                self.keep_lane(Lane {
                    isolation: job.isolation,
                    host: job.host,
                    conn,
                });
            }
            let now = self.net.now_ms();
            if let Some(peer) = self
                .peers
                .iter_mut()
                .find(|peer| peer.isolation == job.isolation)
            {
                for (token, delivered) in job.tokens.iter().zip(&delivered) {
                    peer.client.on_answer(*token, &answer(delivered), now);
                }
            }
        }
        if busy {
            self.remember_failed_exits();
        }
        busy
    }

    fn remember_failed_exits(&mut self) {
        let before = self.failed_exits.len();
        for peer in &self.peers {
            for exit in peer.client.failed_exits() {
                if !self.failed_exits.contains(exit) {
                    if self.failed_exits.len() >= FAILED_EXITS_MAX {
                        self.failed_exits.remove(0);
                    }
                    self.failed_exits.push(*exit);
                }
            }
        }
        if self.failed_exits.len() != before {
            self.storage.save_failed_exits(&self.failed_exits);
        }
    }

    fn pump(&mut self, cx: &mut Context<'_>) -> bool {
        let mut busy = self.pump_streams(cx);
        let now = self.net.now_ms();
        for at in 0..self.peers.len() {
            busy |= self.send_requests(at, now);
        }
        busy || self.failure_unreported(now)
    }

    fn send_requests(&mut self, at: usize, now: u64) -> bool {
        let mut packets: Vec<Request> = Vec::new();
        let mut busy = false;
        // Bound: the client's packet queue and claim slots are bounded.
        while let Some(request) = self
            .peers
            .get_mut(at)
            .and_then(|peer| peer.client.poll_request(now))
        {
            busy = true;
            if matches!(request.purpose, Purpose::Claim) {
                if self.closing_until.is_none() {
                    self.start(at, vec![request], now);
                }
                continue;
            }
            let moved = packets
                .first()
                .is_some_and(|first| first.host != request.host);
            if moved {
                self.send_packets(at, std::mem::take(&mut packets), now);
            }
            packets.push(request);
        }
        self.send_packets(at, packets, now);
        busy
    }

    fn send_packets(&mut self, at: usize, mut packets: Vec<Request>, now: u64) {
        let Some(host) = packets.first().map(|first| first.host.clone()) else {
            return;
        };
        let isolation = self.peers.get(at).map_or(0, |peer| peer.isolation);
        let lanes = self
            .pool
            .iter()
            .filter(|lane| lane.isolation == isolation && lane.host == host)
            .count();
        let share = if sim_canary!("each-packet-dials-the-gateway") {
            1
        } else {
            packets.len().div_ceil(lanes.max(1))
        };
        // Bound: each turn takes at least one of the queue's bounded packets.
        while !packets.is_empty() {
            let rest = packets.split_off(share.min(packets.len()));
            self.start(at, std::mem::replace(&mut packets, rest), now);
        }
    }

    fn start(&mut self, at: usize, requests: Vec<Request>, now: u64) {
        let Some(peer) = self.peers.get_mut(at) else {
            return;
        };
        let Some(first) = requests.first() else {
            return;
        };
        let (isolation, host) = (peer.isolation, first.host.clone());
        let claim = matches!(first.purpose, Purpose::Claim);
        let tokens: Vec<u64> = requests.iter().map(|request| request.token).collect();
        if self.jobs.len() >= JOBS_MAX {
            for token in tokens {
                peer.client.on_answer(token, &Answer::Unreachable, now);
            }
            return;
        }
        let conn = self
            .pool
            .iter()
            .position(|lane| lane.isolation == isolation && lane.host == host)
            .map(|found| self.pool.swap_remove(found).conn);
        let future = self.transport.send(requests, conn);
        self.jobs.push(Job {
            isolation,
            claim,
            tokens,
            host,
            future,
        });
    }

    fn keep_lane(&mut self, lane: Lane<T::Conn>) {
        let live = self
            .peers
            .iter()
            .any(|peer| peer.isolation == lane.isolation);
        let kept = self
            .pool
            .iter()
            .filter(|kept| kept.isolation == lane.isolation && kept.host == lane.host)
            .count();
        if live && kept < LANES_PER_ENTRY {
            self.pool.push(lane);
        }
    }

    fn failure_unreported(&mut self, now: u64) -> bool {
        let peers = &mut self.peers;
        self.slots.iter().any(|slot| {
            !slot.ended
                && slot.held.is_none()
                && peers
                    .iter_mut()
                    .find(|peer| peer.isolation == slot.isolation)
                    .and_then(|peer| peer.client.tunnel_mut(slot.handle, now))
                    .is_some_and(|tunnel| tunnel.failure().is_some())
        })
    }
}

impl<T: Transport> Driver<T> {
    fn pump_streams(&mut self, cx: &mut Context<'_>) -> bool {
        let mut busy = false;
        let now = self.net.now_ms();
        let mut at = 0;
        // Bound: each turn serves or drops one of at most `STREAMS_MAX` streams.
        while let Some(slot) = self.slots.get_mut(at) {
            let gone = Pin::new(&mut slot.alive).poll(cx).is_ready();
            let rested = rest_ends_ms(slot).is_some_and(|end| end <= now);
            if gone || rested {
                self.end_slot(at);
                busy = true;
                continue;
            }
            let Some(slot) = self.slots.get_mut(at) else {
                break;
            };
            let Some(peer) = self
                .peers
                .iter_mut()
                .find(|peer| peer.isolation == slot.isolation)
            else {
                at += 1;
                continue;
            };
            busy |= serve(slot, &mut peer.client, now, cx);
            at += 1;
        }
        busy
    }
}

fn rest_ends_ms(slot: &Slot) -> Option<u64> {
    let rested = slot.rested_ms?;
    (!sim_canary!("resting-stream-lives-on")).then_some(rested.saturating_add(REST_MS_MAX))
}

fn serve(slot: &mut Slot, client: &mut Client, now: u64, cx: &mut Context<'_>) -> bool {
    let mut busy = false;
    if slot.ended {
        return false;
    }
    if !flush_held(slot, cx) {
        return false;
    }
    client.set_resting(slot.handle, slot.rested_ms, now);
    let Some(tunnel) = client.tunnel_mut(slot.handle, now) else {
        slot.held = Some(match slot.rested_ms {
            Some(_) => Chunk::Released,
            None => Chunk::End(Some(Kind::StreamTimeout)),
        });
        slot.ended = true;
        return true;
    };
    let writable = tunnel.writable();
    if writable > slot.last_writable {
        let freed = writable - slot.last_writable;
        slot.credit_held = Some(slot.credit_held.unwrap_or(0) + freed);
    }
    if !slot.queued.is_empty() {
        let took = tunnel.write(&slot.queued, now);
        slot.queued.drain(..took);
        busy |= took > 0;
    }
    if slot.shutdown && slot.queued.is_empty() {
        tunnel.shutdown();
    }
    slot.last_writable = tunnel.writable();
    let ready = tunnel.readable().min(READ_BYTES);
    if ready > 0 {
        let mut buffer = vec![0u8; ready];
        let read = tunnel.read(&mut buffer);
        buffer.truncate(read);
        slot.held = Some(Chunk::Data(buffer));
        busy = true;
    } else if let Some(error) = tunnel.failure() {
        let kind = if sim_canary!("unreachable-reads-as-limit")
            && error.kind == Kind::GatewayUnavailable
        {
            Kind::ClientLimit
        } else {
            error.kind
        };
        slot.held = Some(Chunk::End(Some(kind)));
        slot.ended = true;
        busy = true;
    } else if tunnel.at_eof() {
        slot.held = Some(Chunk::End(None));
        slot.ended = true;
        busy = true;
    }
    flush_held(slot, cx);
    busy
}

fn flush_held(slot: &mut Slot, cx: &mut Context<'_>) -> bool {
    if slot.credit_held.is_some() {
        match slot.credits.poll_send(&mut slot.credit_held, cx) {
            Poll::Ready(_) => slot.credit_held = None,
            Poll::Pending => {}
        }
    }
    if slot.held.is_none() {
        return true;
    }
    match slot.inbound.poll_send(&mut slot.held, cx) {
        Poll::Ready(Ok(())) => true,
        Poll::Ready(Err(_)) => {
            slot.held = None;
            slot.ended = true;
            false
        }
        Poll::Pending => false,
    }
}

impl<T: Transport> Driver<T> {
    fn begin_close(&mut self) {
        if self.closing_until.is_some() {
            return;
        }
        let now = self.net.now_ms();
        self.closing_until = Some(now + CLOSE_MS_MAX);
        self.boot = Boot::Failed(Failure::Closed);
        self.fetch = None;
        for waiting in self.waiting.drain(..) {
            let _ = waiting.reply.send(Err(Failure::Closed));
        }
        for waiter in self.boot_waiters.drain(..) {
            let _ = waiter.send(Err(Failure::Closed));
        }
        for slot in self.slots.drain(..) {
            slot.release();
            if sim_canary!("closed-client-lingers") {
                continue;
            }
            if let Some(peer) = self
                .peers
                .iter_mut()
                .find(|peer| peer.isolation == slot.isolation)
            {
                peer.client.release(slot.handle, now);
            }
        }
    }

    fn closing_done(&self) -> bool {
        let Some(until) = self.closing_until else {
            return false;
        };
        let quiet = self.jobs.iter().all(|job| job.claim)
            && self.peers.iter().all(|peer| !peer.client.wants_to_send());
        quiet || self.net.now_ms() >= until
    }
}
