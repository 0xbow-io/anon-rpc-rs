use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, TryRecvError};
use std::task::Waker;

use super::executor::Executor;
use super::wake::WakeReader;
use super::{MAILBOX_MAX, Shared, Socket, TimerKey};
use crate::bounds::{SOCKETS_MAX, TIMERS_MAX};
use crate::sys;

const WAIT_FOREVER: i32 = -1;
pub(crate) const BUSY_TURNS_MAX: u32 = 16;

struct SocketEntry {
    socket: Arc<Socket>,
    read: bool,
    write: bool,
}

pub(super) struct Reactor {
    shared: Arc<Shared>,
    reader: WakeReader,
    commands: Receiver<Arc<Socket>>,
    commands_open: bool,
    executor: Executor,
    sockets: BTreeMap<sys::Raw, SocketEntry>,
    timers: BinaryHeap<Reverse<(u64, TimerKey)>>,
    due: Vec<Waker>,
    entries: Vec<sys::PollEntry>,
    keys: Vec<sys::Raw>,
    busy_turns: u32,
}

fn bound(count: u32) -> usize {
    usize::try_from(count).unwrap_or(usize::MAX)
}

impl Reactor {
    pub(super) fn new(
        shared: Arc<Shared>,
        reader: WakeReader,
        commands: Receiver<Arc<Socket>>,
    ) -> Self {
        let executor = Executor::new(Arc::clone(&shared.signal));
        Self {
            shared,
            reader,
            commands,
            commands_open: true,
            executor,
            sockets: BTreeMap::new(),
            timers: BinaryHeap::new(),
            due: Vec::new(),
            entries: Vec::new(),
            keys: Vec::new(),
            busy_turns: 0,
        }
    }

    pub(super) fn run(mut self) {
        // Bound: ends on shutdown or once no handle, stream, timer or task is left; a busy loop polls every BUSY_TURNS_MAX turns.
        loop {
            if self.shared.closed.is_set() {
                self.close();
                return;
            }
            let more = self.gather();
            if !self.commands_open && self.executor.is_empty() {
                return;
            }
            if more && self.busy_turns < BUSY_TURNS_MAX {
                self.busy_turns += 1;
            } else {
                let timeout_ms = if more { 0 } else { self.idle_timeout_ms() };
                self.wait(timeout_ms);
                self.busy_turns = 0;
            }
            self.fire_timers();
            self.executor.run();
        }
    }

    fn gather(&mut self) -> bool {
        let more = self.receive();
        self.adopt();
        self.executor.collect();
        more || self.executor.has_ready()
    }

    fn idle_timeout_ms(&mut self) -> i32 {
        self.shared.signal.arm();
        if self.gather() || self.shared.closed.is_set() {
            self.shared.signal.disarm();
            return 0;
        }
        self.timeout_ms()
    }

    fn adopt(&mut self) {
        let executor = &mut self.executor;
        self.shared.spawns.with(|spawns| {
            for spawned in spawns.queue.drain(..) {
                executor.adopt(spawned);
            }
        });
    }

    fn receive(&mut self) -> bool {
        self.shared.timers.move_armed(&mut self.timers);
        if !self.commands_open {
            return false;
        }
        for _ in 0..MAILBOX_MAX {
            match self.commands.try_recv() {
                Ok(socket) => self.watch(socket),
                Err(TryRecvError::Empty) => return false,
                Err(TryRecvError::Disconnected) => {
                    self.commands_open = false;
                    return false;
                }
            }
        }
        true
    }

    fn watch(&mut self, socket: Arc<Socket>) {
        let wakers = socket.watch.with(|watch| {
            watch.queued = false;
            [watch.read.is_some(), watch.write.is_some()]
        });
        let [read, write] = wakers;
        if let Some(entry) = self.sockets.get_mut(&socket.raw) {
            entry.read |= read;
            entry.write |= write;
            return;
        }
        if !read && !write {
            return;
        }
        if self.sockets.len() >= bound(SOCKETS_MAX) {
            self.sockets
                .retain(|_, kept| Arc::strong_count(&kept.socket) > 1);
        }
        assert!(
            self.sockets.len() < bound(SOCKETS_MAX),
            "every live socket holds a permit"
        );
        let raw = socket.raw;
        self.sockets.insert(
            raw,
            SocketEntry {
                socket,
                read,
                write,
            },
        );
    }

    fn timeout_ms(&self) -> i32 {
        let Some(Reverse((deadline_ms, _))) = self.timers.peek() else {
            return WAIT_FOREVER;
        };
        let wait_ms = deadline_ms.saturating_sub(self.shared.clock.tick_ms());
        i32::try_from(wait_ms).unwrap_or(i32::MAX)
    }

    fn wait(&mut self, timeout_ms: i32) {
        self.sockets
            .retain(|_, entry| Arc::strong_count(&entry.socket) > 1);
        self.entries.clear();
        self.keys.clear();
        self.entries
            .push(sys::PollEntry::new(self.reader.raw(), true, false));
        for (key, entry) in &self.sockets {
            if entry.read || entry.write {
                self.entries
                    .push(sys::PollEntry::new(*key, entry.read, entry.write));
                self.keys.push(*key);
            }
        }
        let polled = sys::wait(&mut self.entries, timeout_ms);
        self.shared.signal.disarm();
        if !matches!(polled, Ok(1..)) {
            return;
        }
        if self
            .entries
            .first()
            .copied()
            .is_some_and(sys::PollEntry::readable)
        {
            self.reader.drain();
        }
        for (entry, key) in self.entries.iter().skip(1).zip(&self.keys) {
            let Some(kept) = self.sockets.get_mut(key) else {
                continue;
            };
            let read = kept.read && entry.readable();
            let write = kept.write && entry.writable();
            if !read && !write {
                continue;
            }
            kept.read &= !read;
            kept.write &= !write;
            let wakers = kept
                .socket
                .watch
                .with(|watch| [watch.read.take_if(|_| read), watch.write.take_if(|_| write)]);
            for waker in wakers.into_iter().flatten() {
                waker.wake();
            }
        }
    }

    fn fire_timers(&mut self) {
        let Some(Reverse((first_ms, _))) = self.timers.peek() else {
            return;
        };
        let now_ms = self.shared.clock.tick_ms();
        if *first_ms > now_ms {
            return;
        }
        let timers = &mut self.timers;
        let due = (0..TIMERS_MAX).map_while(|_| {
            let Reverse((deadline_ms, _)) = timers.peek()?;
            if *deadline_ms > now_ms {
                return None;
            }
            timers.pop().map(|Reverse((_, key))| key)
        });
        self.shared.timers.fire(due, &mut self.due);
        for waker in self.due.drain(..) {
            waker.wake();
        }
    }

    fn close(&mut self) {
        for _ in 0..MAILBOX_MAX {
            let Ok(socket) = self.commands.try_recv() else {
                break;
            };
            wake_socket(&socket);
        }
        for entry in std::mem::take(&mut self.sockets).into_values() {
            wake_socket(&entry.socket);
        }
        super::helpers::wake_waiters(&self.shared);
        self.timers.clear();
        self.shared.timers.wake_all(&mut self.due);
        for waker in self.due.drain(..) {
            waker.wake();
        }
        self.executor.close();
        let queued = self.shared.spawns.with(|spawns| {
            spawns.sealed = true;
            std::mem::take(&mut spawns.queue)
        });
        drop(queued);
    }
}

fn wake_socket(socket: &Socket) {
    let wakers = socket
        .watch
        .with(|watch| [watch.read.take(), watch.write.take()]);
    for waker in wakers.into_iter().flatten() {
        waker.wake();
    }
}
