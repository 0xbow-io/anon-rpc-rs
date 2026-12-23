use core::ffi::{c_int, c_uint};
use std::fs::File;
use std::io::{ErrorKind, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};

use super::{Raw, Readiness, Writes, last_error};

const EPOLLIN: u32 = 0x1;
const EPOLLOUT: u32 = 0x4;
const EPOLLERR: u32 = 0x8;
const EPOLLHUP: u32 = 0x10;
const EPOLLRDHUP: u32 = 0x2000;
const EPOLLET: u32 = 1 << 31;
const EPOLL_CTL_ADD: c_int = 1;
const EPOLL_CTL_DEL: c_int = 2;
const EPOLL_CLOEXEC: c_int = 0o2_000_000;
const EFD_CLOEXEC: c_int = 0o2_000_000;
const EFD_NONBLOCK: c_int = 0o4_000;
const READ_DONE: u32 = EPOLLIN | EPOLLRDHUP | EPOLLHUP | EPOLLERR;
const WRITE_DONE: u32 = EPOLLOUT | EPOLLHUP | EPOLLERR;
pub(crate) const WAKE_TOKEN: usize = usize::MAX;

pub(crate) const EVENTS_MAX: usize = 64;

#[cfg_attr(target_arch = "x86_64", repr(C, packed))]
#[cfg_attr(not(target_arch = "x86_64"), repr(C))]
#[derive(Clone, Copy, Debug)]
pub(crate) struct EpollEvent {
    events: u32,
    data: u64,
}

const EMPTY: EpollEvent = EpollEvent { events: 0, data: 0 };

#[cfg(kani)]
use crate::proofs::system::{epoll_create1, epoll_ctl, epoll_wait, eventfd};

#[cfg(not(kani))]
unsafe extern "C" {
    fn epoll_create1(flags: c_int) -> c_int;
    fn epoll_ctl(queue: c_int, operation: c_int, fd: c_int, event: *mut EpollEvent) -> c_int;
    fn epoll_wait(queue: c_int, events: *mut EpollEvent, capacity: c_int, timeout_ms: c_int)
    -> c_int;
    fn eventfd(initial: c_uint, flags: c_int) -> c_int;
}

pub(crate) struct Poller {
    queue: OwnedFd,
    wake: File,
}

pub(crate) struct Events {
    list: [EpollEvent; EVENTS_MAX],
    count: usize,
}

impl Events {
    pub(crate) fn new() -> Self {
        Self {
            list: [EMPTY; EVENTS_MAX],
            count: 0,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.count
    }

    pub(crate) fn is_full(&self) -> bool {
        self.count == EVENTS_MAX
    }

    pub(crate) fn get(&self, index: usize) -> Option<Readiness> {
        if index >= self.count {
            return None;
        }
        let EpollEvent { events, data } = *self.list.get(index)?;
        let token = usize::try_from(data).unwrap_or(WAKE_TOKEN);
        Some(Readiness {
            token,
            wake: token == WAKE_TOKEN,
            read: events & READ_DONE != 0,
            write: events & WRITE_DONE != 0,
            ended: events & (EPOLLRDHUP | EPOLLHUP | EPOLLERR) != 0,
        })
    }
}

fn owned(raw: c_int) -> Result<OwnedFd, ErrorKind> {
    if raw < 0 {
        return Err(last_error());
    }
    // SAFETY: `raw` is a fresh descriptor that the call just returned and nothing else owns.
    Ok(unsafe { OwnedFd::from_raw_fd(raw) })
}

impl Poller {
    pub(crate) fn new() -> Result<Self, ErrorKind> {
        // SAFETY: `epoll_create1` reads only its flags and returns a descriptor or -1.
        let queue = owned(unsafe { epoll_create1(EPOLL_CLOEXEC) })?;
        // SAFETY: `eventfd` reads only its two integer arguments and returns a descriptor or -1.
        let wake = File::from(owned(unsafe { eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK) })?);
        let poller = Self { queue, wake };
        poller.add(poller.wake.as_raw_fd(), EPOLLIN | EPOLLET, WAKE_TOKEN)?;
        Ok(poller)
    }

    fn add(&self, raw: Raw, events: u32, token: usize) -> Result<(), ErrorKind> {
        self.control(EPOLL_CTL_ADD, raw, events, token)
    }

    fn control(&self, operation: c_int, raw: Raw, events: u32, token: usize) -> Result<(), ErrorKind> {
        let data = u64::try_from(token).map_err(|_| ErrorKind::InvalidInput)?;
        let mut event = EpollEvent { events, data };
        // SAFETY: `event` is one initialized `struct epoll_event` laid out as `sys/epoll.h`
        // declares it, borrowed for the call, which only reads it.
        let done = unsafe {
            epoll_ctl(
                self.queue.as_raw_fd(),
                operation,
                raw,
                &raw mut event,
            )
        };
        if done < 0 {
            return Err(last_error());
        }
        Ok(())
    }

    pub(crate) fn register(&self, raw: Raw, token: usize, _writes: Writes) -> Result<(), ErrorKind> {
        assert!(token != WAKE_TOKEN, "the wake token names no socket");
        self.add(raw, EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET, token)
    }

    pub(crate) fn deregister(&self, raw: Raw, token: usize, _writes: Writes) {
        self.control(EPOLL_CTL_DEL, raw, 0, token).unwrap_or(());
    }

    pub(crate) fn raw_fd(&self) -> RawFd {
        self.queue.as_raw_fd()
    }

    #[expect(
        clippy::unused_self,
        clippy::unnecessary_wraps,
        reason = "one signature for both queues: epoll watches writes from the start, kqueue adds them on demand"
    )]
    pub(crate) fn watch_writes(&self, _raw: Raw, _token: usize) -> Result<(), ErrorKind> {
        Ok(())
    }

    pub(crate) fn wake(&self) -> Result<(), ErrorKind> {
        let one = 1_u64.to_ne_bytes();
        match (&self.wake).write(&one) {
            Ok(_) => Ok(()),
            Err(error) if error.kind() == ErrorKind::WouldBlock => {
                let mut sink = [0_u8; 8];
                drop((&self.wake).read(&mut sink));
                (&self.wake)
                    .write(&one)
                    .map(drop)
                    .map_err(|error| error.kind())
            }
            Err(error) => Err(error.kind()),
        }
    }

    pub(crate) fn wait(&self, events: &mut Events, timeout_ms: i32) -> Result<(), ErrorKind> {
        events.count = 0;
        let capacity = c_int::try_from(events.list.len()).map_err(|_| ErrorKind::InvalidInput)?;
        // SAFETY: `events.list` is `capacity` initialized `struct epoll_event`s, borrowed
        // mutably for the call, which writes at most `capacity` of them.
        let ready = unsafe {
            epoll_wait(
                self.queue.as_raw_fd(),
                events.list.as_mut_ptr(),
                capacity,
                timeout_ms,
            )
        };
        if ready < 0 {
            return Err(last_error());
        }
        let ready = usize::try_from(ready).map_err(|_| ErrorKind::InvalidData)?;
        if ready > events.list.len() {
            return Err(ErrorKind::InvalidData);
        }
        events.count = ready;
        Ok(())
    }
}
