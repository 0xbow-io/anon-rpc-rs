use std::{
    collections::{BTreeMap, VecDeque},
    future::poll_fn,
    sync::Arc,
    task::Poll,
    time::Duration,
};

use channel::{mpsc, oneshot};
use poll_loop::Net;

use super::{
    Channels, Closed, Command, GroupOptions, Lines, POOL_CALLS_MAX, POOL_MAILBOX_MAX, PoolStarter,
    RELEASES_MAX, Release, WorkerPoolOptions,
    flags::{Binding, Dirty, Ended, Flags, Tally},
};
use crate::{
    AnonRpcWorker, Error, ErrorCode,
    replacing::{Replacing, ReplacingOptions},
    worker::is_canceled,
};

const CANARY_TABLE_MAX: u64 = 1 << 16;

type Start = Arc<dyn Fn() -> AnonRpcWorker + Send + Sync>;

struct GroupState {
    key: String,
    current: Option<u64>,
    generation: u64,
    idle_close: Option<Duration>,
    call_timeout: Option<Duration>,
}

struct Use {
    group: u64,
    replacing: Replacing,
    busy: u32,
    reading: u32,
    last_called: u64,
    draining: bool,
    tally: Arc<Tally>,
}

struct Spare {
    id: u64,
    worker: AnonRpcWorker,
}

struct Pool {
    start: Start,
    options: WorkerPoolOptions,
    net: Arc<dyn Net>,
    channels: Channels,
    closed_groups: std::sync::mpsc::Receiver<Closed>,
    groups: BTreeMap<u64, GroupState>,
    keys: BTreeMap<String, u64>,
    uses: BTreeMap<u64, Use>,
    ended: Vec<(u64, Ended)>,
    canary_bound: u64,
    spares: VecDeque<Spare>,
    waiting: VecDeque<(u64, oneshot::Sender<Result<AnonRpcWorker, Error>>)>,
    holders: Vec<(u64, AnonRpcWorker)>,
    next_id: u64,
    clock: u64,
    calls: u32,
    closed: bool,
}

pub(super) fn spawn(
    start: Start,
    options: WorkerPoolOptions,
    net: &Arc<dyn Net>,
) -> Result<Channels, Error> {
    let (mailbox, commands) = mpsc::channel(POOL_MAILBOX_MAX);
    let (releases, release_queue) = mpsc::channel(RELEASES_MAX);
    let (closing, closed_groups) = std::sync::mpsc::channel();
    let channels = Arc::new(Lines {
        mailbox,
        releases,
        dirty: Dirty::new(),
        closing,
        flags: Flags::new(),
    });
    let pool = Pool {
        start,
        options,
        net: net.clone(),
        channels: channels.clone(),
        closed_groups,
        groups: BTreeMap::new(),
        keys: BTreeMap::new(),
        uses: BTreeMap::new(),
        ended: Vec::new(),
        canary_bound: 0,
        spares: VecDeque::new(),
        waiting: VecDeque::new(),
        holders: Vec::new(),
        next_id: 0,
        clock: 0,
        calls: 0,
        closed: false,
    };
    net.spawn(Box::pin(pool.run(commands, release_queue)))
        .map_err(|_| Error::new(ErrorCode::QueueFull, "the network loop is full"))?;
    Ok(channels)
}

enum Event {
    Release(Release),
    Command(Command),
    Gone,
}

impl Pool {
    async fn run(
        mut self,
        mut commands: mpsc::Receiver<Command>,
        mut released: mpsc::Receiver<Release>,
    ) {
        // Bound: each turn handles one message, and the loop ends once the pool is closed and drained.
        loop {
            let event = poll_fn(|cx| {
                if let Poll::Ready(Some(release)) = released.poll_recv(cx) {
                    return Poll::Ready(Event::Release(release));
                }
                commands
                    .poll_recv(cx)
                    .map(|command| command.map_or(Event::Gone, Event::Command))
            })
            .await;
            match event {
                Event::Release(release) => self.release(release),
                Event::Command(command) => self.command(command),
                Event::Gone => break,
            }
            if self.closed && self.holders.is_empty() && self.uses.is_empty() {
                break;
            }
        }
        self.close();
    }

    fn id(&mut self) -> u64 {
        self.next_id += 1;
        self.next_id
    }

    fn live(&self) -> usize {
        self.spares.len() + self.holders.len()
    }

    fn closings(&mut self) {
        // Bound: one message per group handle, which closes once.
        while let Ok((key, binding)) = self.closed_groups.try_recv() {
            self.close_bound(&key, &binding);
        }
        if self.channels.flags.is_closed() {
            self.close();
        }
    }

    fn command(&mut self, command: Command) {
        if matches!(command, Command::Close) || !sim_canary!("pool-loses-a-close-on-a-full-mailbox")
        {
            self.closings();
        }
        match command {
            Command::Touch {
                key,
                binding,
                options,
            } => {
                if !self.closed {
                    self.bind(Some(&key), &binding, options);
                    self.refill();
                }
            }
            Command::Begin {
                key,
                binding,
                options,
                reply,
            } => {
                let begun = self.begin(key.as_deref(), &binding, options);
                let _ = reply.send(begun);
            }
            Command::Start { use_id, reply } => self.start_for(use_id, reply),
            Command::SpareFailed(id) => self.spare_failed(id),
            Command::IdleFire { group, generation } => self.idle_fire(group, generation),
            Command::DeadlineFire(use_id) => {
                if !sim_canary!("pool-drain-never-times-out") {
                    self.close_use(use_id);
                }
            }
            Command::Close => {}
            #[cfg(feature = "test-route")]
            Command::Waiting(reply) => {
                self.waiting.retain_mut(|(_, waiter)| !is_canceled(waiter));
                let _ = reply.send(u32::try_from(self.waiting.len()).unwrap_or(u32::MAX));
            }
        }
    }

    fn release(&mut self, release: Release) {
        match release {
            Release::Tallied => self.tallied(),
            Release::Retired(worker) => self.retired(&worker),
        }
    }

    fn keyed(&mut self, key: &str, options: GroupOptions) -> u64 {
        if let Some(group) = self.keys.get(key) {
            return *group;
        }
        let group = self.id();
        self.keys.insert(key.to_owned(), group);
        self.groups.insert(
            group,
            GroupState {
                key: key.to_owned(),
                current: None,
                generation: 0,
                idle_close: options.idle_close.or(self.options.idle_close),
                call_timeout: if sim_canary!("pool-group-keeps-the-pools-timeout") {
                    self.options.call_timeout
                } else {
                    options.call_timeout.or(self.options.call_timeout)
                },
            },
        );
        group
    }

    fn bind(&mut self, key: Option<&str>, binding: &Binding, options: GroupOptions) -> u64 {
        if let Some(group) = binding.group() {
            return group;
        }
        let Some(key) = key else {
            let gone = self.id();
            binding.bind(gone);
            return gone;
        };
        let group = self.keyed(key, options);
        if sim_canary!("pool-binds-handles-in-a-table") {
            if self.canary_bound >= CANARY_TABLE_MAX {
                return group;
            }
            self.canary_bound += 1;
        }
        binding.bind(group);
        group
    }

    fn close_bound(&mut self, key: &str, binding: &Binding) {
        if sim_canary!("pool-close-skips-its-group") {
            return;
        }
        let group = match (binding.group(), self.keys.get(key).copied()) {
            (Some(group), _) => group,
            (None, _) if sim_canary!("pool-binds-handles-in-a-table") => return,
            (None, Some(group)) => {
                binding.bind(group);
                group
            }
            (None, None) => {
                let gone = self.id();
                binding.bind(gone);
                return;
            }
        };
        self.close_group(group);
    }

    fn begin(
        &mut self,
        key: Option<&str>,
        binding: &Binding,
        options: GroupOptions,
    ) -> Result<(Replacing, Arc<Tally>), Error> {
        if self.closed {
            return Err(Error::closed());
        }
        let known = binding.group().is_some();
        let group = self.bind(key, binding, options);
        if known && !self.groups.contains_key(&group) {
            return Err(Error::closed());
        }
        if self.calls >= POOL_CALLS_MAX {
            return Err(Error::new(
                ErrorCode::QueueFull,
                "too many calls are waiting",
            ));
        }
        let current = self.groups.get(&group).and_then(|state| state.current);
        let use_id = match current.filter(|id| self.uses.get(id).is_some_and(|used| !used.draining))
        {
            Some(id) => id,
            None => self.new_use(group),
        };
        self.clock += 1;
        let clock = self.clock;
        if let Some(state) = self.groups.get_mut(&group) {
            state.generation += 1;
            state.current = Some(use_id);
        }
        let used = self.uses.get_mut(&use_id).ok_or_else(Error::closed)?;
        used.busy += 1;
        used.last_called = clock;
        self.calls += 1;
        Ok((used.replacing.clone(), used.tally.clone()))
    }

    fn call_timeout(&self, group: u64) -> Option<Duration> {
        self.groups.get(&group).and_then(|state| state.call_timeout)
    }

    fn new_use(&mut self, group: u64) -> u64 {
        let use_id = self.id();
        let starter = PoolStarter {
            channels: self.channels.clone(),
            use_id,
        };
        let options = ReplacingOptions {
            call_timeout: self.call_timeout(group),
            ready_timeout: self.options.ready_timeout,
        };
        let replacing = Replacing::new(Arc::new(starter), options, self.net.clone());
        self.uses.insert(
            use_id,
            Use {
                group,
                replacing,
                busy: 0,
                reading: 0,
                last_called: 0,
                draining: false,
                tally: Arc::new(Tally::new()),
            },
        );
        use_id
    }

    fn tallied(&mut self) {
        self.channels.dirty.clear();
        let mut ended = std::mem::take(&mut self.ended);
        let taken = self.uses.iter().map(|(id, used)| (*id, used.tally.take()));
        ended.extend(taken.filter(|(_, tally)| !tally.is_empty()));
        for (use_id, tally) in ended.drain(..) {
            self.ended_calls(use_id, tally);
        }
        self.ended = ended;
    }

    fn ended_calls(&mut self, use_id: u64, ended: Ended) {
        let Some(used) = self.uses.get_mut(&use_id) else {
            return;
        };
        let unbusy = ended.busy + ended.answered;
        let gone = ended.busy + ended.reading;
        assert!(used.busy >= unbusy && used.reading + ended.answered >= ended.reading);
        assert!(self.calls >= gone);
        used.busy -= unbusy;
        used.reading = used.reading + ended.answered - ended.reading;
        self.calls -= gone;
        if ended.busy > 0 && sim_canary!("pool-abort-ends-its-group") {
            return self.close_use(use_id);
        }
        if unbusy > 0 && used.busy == 0 && !used.draining {
            let group = used.group;
            self.idle_after(group);
        }
        self.settle(use_id);
    }

    fn idle_after(&self, group: u64) {
        let Some(state) = self.groups.get(&group) else {
            return;
        };
        if let Some(idle_close) = state.idle_close {
            let generation = state.generation;
            self.after(idle_close, Command::IdleFire { group, generation });
        }
    }

    fn settle(&mut self, use_id: u64) {
        if self.uses.get(&use_id).is_some_and(|used| {
            used.draining
                && used.busy == 0
                && (used.reading == 0 || sim_canary!("pool-drain-ignores-bodies"))
        }) {
            self.close_use(use_id);
        }
    }

    fn after(&self, delay: Duration, command: Command) {
        let net = self.net.clone();
        let mut mailbox = self.channels.mailbox.clone();
        let delay_ms = u64::try_from(delay.as_millis()).unwrap_or(u64::MAX);
        let timer = async move {
            if net
                .sleep_until_ms(net.now_ms().saturating_add(delay_ms))
                .await
                .is_ok()
            {
                let _ = mailbox.send(command).await;
            }
        };
        let _ = self.net.spawn(Box::pin(timer));
    }

    fn idle_fire(&mut self, group: u64, generation: u64) {
        if sim_canary!("pool-idle-never-closes") {
            return;
        }
        let Some(state) = self.groups.get_mut(&group) else {
            return;
        };
        if state.generation != generation {
            return;
        }
        let Some(current) = state.current else {
            return;
        };
        if self.uses.get(&current).is_some_and(|used| {
            used.busy > 0 || (used.reading > 0 && sim_canary!("pool-idle-waits-for-bodies"))
        }) {
            return;
        }
        state.current = None;
        self.close_use(current);
    }

    fn close_use(&mut self, use_id: u64) {
        if let Some(used) = self.uses.remove(&use_id) {
            let open_calls = used.busy + used.reading;
            assert!(open_calls <= self.calls);
            self.calls -= open_calls;
            used.replacing.close();
        }
    }

    fn close_group(&mut self, group: u64) {
        let Some(state) = self.groups.remove(&group) else {
            return;
        };
        if self.keys.get(&state.key) == Some(&group) {
            self.keys.remove(&state.key);
        }
        let closing: Vec<u64> = self
            .uses
            .iter()
            .filter(|(_, used)| used.group == group)
            .map(|(id, _)| *id)
            .collect();
        for use_id in closing {
            self.close_use(use_id);
        }
    }

    fn close(&mut self) {
        if self.closed {
            return;
        }
        self.closed = true;
        for (_, waiter) in self.waiting.drain(..) {
            let _ = waiter.send(Err(Error::closed()));
        }
        let groups: Vec<u64> = self.groups.keys().copied().collect();
        if !sim_canary!("pool-close-spares-groups") {
            for group in groups {
                self.close_group(group);
            }
        }
        if sim_canary!("pool-close-keeps-spares") {
            self.spares.clear();
        }
        for spare in self.spares.drain(..) {
            spare.worker.close();
        }
    }

    fn start_for(&mut self, use_id: u64, reply: oneshot::Sender<Result<AnonRpcWorker, Error>>) {
        if self.closed || !self.uses.contains_key(&use_id) {
            let _ = reply.send(Err(Error::closed()));
            return;
        }
        let shared = self
            .holders
            .first()
            .filter(|_| sim_canary!("pool-groups-share-a-worker"))
            .map(|(_, held)| held.clone());
        if let Some(worker) = shared {
            self.hand(use_id, worker, reply);
        } else if !sim_canary!("pool-spare-passed-over")
            && let Some(spare) = self.spares.pop_front()
        {
            self.hand(use_id, spare.worker, reply);
        } else if self.live() < self.options.max_workers
            || sim_canary!("pool-overspends-its-budget")
        {
            let worker = (self.start)();
            self.hand(use_id, worker, reply);
        } else {
            self.waiting.push_back((use_id, reply));
        }
        self.grant();
        self.refill();
        self.turnover();
    }

    fn hand(
        &mut self,
        use_id: u64,
        worker: AnonRpcWorker,
        reply: oneshot::Sender<Result<AnonRpcWorker, Error>>,
    ) {
        self.holders.push((use_id, worker.clone()));
        if let Err(Ok(worker)) = reply.send(Ok(worker)) {
            worker.close();
            self.holders.pop();
        }
    }

    fn retired(&mut self, worker: &AnonRpcWorker) {
        worker.close();
        let Some(at) = self.holders.iter().position(|(_, held)| held.same(worker)) else {
            return;
        };
        self.holders.swap_remove(at);
        if sim_canary!("pool-freed-place-goes-to-a-spare") {
            let id = self.id();
            let worker = (self.start)();
            self.watch_spare(id, worker.clone());
            self.spares.push_back(Spare { id, worker });
            return;
        }
        self.grant();
        self.refill();
        self.turnover();
    }

    fn grant(&mut self) {
        // Bound: each turn removes one waiter, and at most POOL_CALLS_MAX wait.
        while !self.spares.is_empty() || self.live() < self.options.max_workers {
            let next = if sim_canary!("pool-serves-newest-waiter-first") {
                self.waiting.pop_back()
            } else {
                self.waiting.pop_front()
            };
            let Some((use_id, mut reply)) = next else {
                return;
            };
            if is_canceled(&mut reply) || !self.uses.contains_key(&use_id) {
                let _ = reply.send(Err(Error::closed()));
                continue;
            }
            let worker = match self.spares.pop_front() {
                Some(spare) => spare.worker,
                None => (self.start)(),
            };
            self.hand(use_id, worker, reply);
        }
    }

    fn refill(&mut self) {
        self.waiting.retain_mut(|(_, waiter)| !is_canceled(waiter));
        // Bound: each turn adds one spare, and live workers stay at most max_workers.
        while !self.closed
            && self.spares.len() < self.options.spare
            && self.live() < self.options.max_workers
            && self.waiting.is_empty()
        {
            let id = self.id();
            let worker = (self.start)();
            self.watch_spare(id, worker.clone());
            self.spares.push_back(Spare { id, worker });
        }
    }

    fn watch_spare(&self, id: u64, worker: AnonRpcWorker) {
        let net = self.net.clone();
        let mut mailbox = self.channels.mailbox.clone();
        let ready_timeout_ms = self
            .options
            .ready_timeout
            .map(|timeout| u64::try_from(timeout.as_millis()).unwrap_or(u64::MAX));
        let watch = async move {
            let ready = match ready_timeout_ms {
                Some(timeout_ms) => {
                    let deadline = net.sleep_until_ms(net.now_ms().saturating_add(timeout_ms));
                    crate::replacing::head_or(worker.ready(), Some(deadline)).await
                }
                None => Some(worker.ready().await),
            };
            if !matches!(ready, Some(Ok(()))) {
                let _ = mailbox.send(Command::SpareFailed(id)).await;
            }
        };
        let _ = self.net.spawn(Box::pin(watch));
    }

    fn spare_failed(&mut self, id: u64) {
        if let Some(at) = self.spares.iter().position(|spare| spare.id == id)
            && let Some(spare) = self.spares.remove(at)
        {
            spare.worker.close();
            self.grant();
            self.turnover();
            if sim_canary!("pool-failed-spare-restarts") {
                self.refill();
            }
        }
    }

    fn turnover(&mut self) {
        self.waiting.retain_mut(|(_, waiter)| !is_canceled(waiter));
        let waiting = self.waiting.len();
        let mut held: Vec<u64> = self.holders.iter().map(|(use_id, _)| *use_id).collect();
        held.sort_unstable();
        held.dedup();
        let draining = held
            .iter()
            .filter(|id| self.uses.get(id).is_some_and(|used| used.draining))
            .count();
        let mut candidates: Vec<(u64, u64)> = held
            .iter()
            .filter_map(|id| {
                self.uses
                    .get(id)
                    .filter(|used| !used.draining)
                    .map(|used| (used.last_called, *id))
            })
            .collect();
        candidates.sort_unstable();
        if sim_canary!("pool-turnover-drains-newest") {
            candidates.reverse();
        }
        for (_, use_id) in candidates
            .into_iter()
            .take(waiting.saturating_sub(draining))
        {
            self.detach(use_id);
        }
    }

    fn detach(&mut self, use_id: u64) {
        let Some(used) = self.uses.get_mut(&use_id) else {
            return;
        };
        used.draining = true;
        let (group, idle) = (
            used.group,
            ((used.busy == 0) && ((used.reading == 0) | sim_canary!("pool-drain-ignores-bodies")))
                | sim_canary!("pool-drain-cuts-calls"),
        );
        if let Some(state) = self.groups.get_mut(&group)
            && state.current == Some(use_id)
        {
            state.current = None;
            state.generation += 1;
        }
        if idle {
            self.close_use(use_id);
        } else if let Some(call_timeout) = self.call_timeout(group) {
            self.after(call_timeout, Command::DeadlineFire(use_id));
        }
    }
}
