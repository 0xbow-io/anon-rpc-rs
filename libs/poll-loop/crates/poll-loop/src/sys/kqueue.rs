use core::ffi::c_int;
use std::io::ErrorKind;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};

use super::{Raw, Readiness, Writes, last_error};

const EVFILT_READ: i16 = -1;
const EVFILT_WRITE: i16 = -2;
const EVFILT_USER: i16 = -10;
const EV_ADD: u16 = 0x1;
const EV_DELETE: u16 = 0x2;
const EV_ONESHOT: u16 = 0x10;
const EV_CLEAR: u16 = 0x20;
const EV_ERROR: u16 = 0x4000;
const EV_EOF: u16 = 0x8000;
const NOTE_TRIGGER: u32 = 0x0100_0000;
const F_SETFD: c_int = 2;
const FD_CLOEXEC: c_int = 1;
const WAKE_IDENT: usize = 0;
pub(crate) const WAKE_TOKEN: usize = usize::MAX;

pub(crate) const EVENTS_MAX: usize = 64;

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct Kevent {
    ident: usize,
    filter: i16,
    flags: u16,
    fflags: u32,
    data: isize,
    udata: usize,
}

#[repr(C)]
pub(crate) struct Timespec {
    seconds: i64,
    nanoseconds: i64,
}

const EMPTY: Kevent = Kevent {
    ident: 0,
    filter: 0,
    flags: 0,
    fflags: 0,
    data: 0,
    udata: 0,
};

#[cfg(kani)]
use crate::proofs::system::{fcntl, kevent, kqueue};

#[cfg(not(kani))]
unsafe extern "C" {
    fn kqueue() -> c_int;
    fn kevent(
        queue: c_int,
        changes: *const Kevent,
        change_count: c_int,
        events: *mut Kevent,
        event_count: c_int,
        timeout: *const Timespec,
    ) -> c_int;
    fn fcntl(fd: c_int, command: c_int, argument: c_int) -> c_int;
}

fn socket_change(raw: Raw, token: usize, filter: i16, flags: u16) -> Result<Kevent, ErrorKind> {
    assert!(token != WAKE_TOKEN, "the wake token names no socket");
    Ok(Kevent {
        ident: usize::try_from(raw).map_err(|_| ErrorKind::InvalidInput)?,
        filter,
        flags,
        fflags: 0,
        data: 0,
        udata: token,
    })
}

pub(crate) struct Poller {
    queue: OwnedFd,
}

pub(crate) struct Events {
    list: [Kevent; EVENTS_MAX],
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
        let event = self.list.get(index)?;
        let failed = event.flags & EV_ERROR != 0;
        Some(Readiness {
            token: event.udata,
            wake: event.filter == EVFILT_USER,
            read: event.filter == EVFILT_READ || failed,
            write: event.filter == EVFILT_WRITE || failed,
            ended: event.flags & (EV_EOF | EV_ERROR) != 0,
        })
    }
}

impl Poller {
    pub(crate) fn new() -> Result<Self, ErrorKind> {
        // SAFETY: `kqueue` takes no arguments and returns a new descriptor or -1.
        let raw = unsafe { kqueue() };
        if raw < 0 {
            return Err(last_error());
        }
        // SAFETY: `raw` is a fresh descriptor that nothing else owns.
        let queue = unsafe { OwnedFd::from_raw_fd(raw) };
        // SAFETY: `fcntl` with `F_SETFD` reads only its integer arguments.
        if unsafe { fcntl(raw, F_SETFD, FD_CLOEXEC) } < 0 {
            return Err(last_error());
        }
        let poller = Self { queue };
        poller.change(&[Kevent {
            ident: WAKE_IDENT,
            filter: EVFILT_USER,
            flags: EV_ADD | EV_CLEAR,
            fflags: 0,
            data: 0,
            udata: WAKE_TOKEN,
        }])?;
        Ok(poller)
    }

    fn change(&self, changes: &[Kevent]) -> Result<(), ErrorKind> {
        let count = c_int::try_from(changes.len()).map_err(|_| ErrorKind::InvalidInput)?;
        // SAFETY: `count` initialized `struct kevent`s laid out as `sys/event.h` declares them,
        // read during the call; no event list and no timeout are passed, so nothing is written.
        let done = unsafe {
            kevent(
                self.queue.as_raw_fd(),
                changes.as_ptr(),
                count,
                core::ptr::null_mut(),
                0,
                core::ptr::null(),
            )
        };
        if done < 0 {
            return Err(last_error());
        }
        Ok(())
    }

    pub(crate) fn register(&self, raw: Raw, token: usize, writes: Writes) -> Result<(), ErrorKind> {
        let read = socket_change(raw, token, EVFILT_READ, EV_ADD | EV_CLEAR)?;
        let flags = match writes {
            Writes::Unwatched => return self.change(&[read]),
            Writes::Once => EV_ADD | EV_ONESHOT,
            Writes::Watched => EV_ADD | EV_CLEAR,
        };
        let write = socket_change(raw, token, EVFILT_WRITE, flags)?;
        self.change(&[read, write])
    }

    pub(crate) fn deregister(&self, raw: Raw, token: usize, writes: Writes) {
        let filters = [EVFILT_READ, EVFILT_WRITE];
        let count = if matches!(writes, Writes::Unwatched) {
            1
        } else {
            2
        };
        for filter in filters.into_iter().take(count) {
            if let Ok(change) = socket_change(raw, token, filter, EV_DELETE) {
                self.change(&[change]).unwrap_or(());
            }
        }
    }

    pub(crate) fn raw_fd(&self) -> RawFd {
        self.queue.as_raw_fd()
    }

    pub(crate) fn watch_writes(&self, raw: Raw, token: usize) -> Result<(), ErrorKind> {
        self.change(&[socket_change(raw, token, EVFILT_WRITE, EV_ADD | EV_CLEAR)?])
    }

    pub(crate) fn wake(&self) -> Result<(), ErrorKind> {
        self.change(&[Kevent {
            ident: WAKE_IDENT,
            filter: EVFILT_USER,
            flags: 0,
            fflags: NOTE_TRIGGER,
            data: 0,
            udata: WAKE_TOKEN,
        }])
    }

    pub(crate) fn wait(&self, events: &mut Events, timeout_ms: i32) -> Result<(), ErrorKind> {
        events.count = 0;
        let timeout = u32::try_from(timeout_ms).ok().map(|ms| Timespec {
            seconds: i64::from(ms / 1000),
            nanoseconds: i64::from(ms % 1000) * 1_000_000,
        });
        let timeout_ptr = timeout
            .as_ref()
            .map_or(core::ptr::null(), core::ptr::from_ref);
        let capacity = c_int::try_from(events.list.len()).map_err(|_| ErrorKind::InvalidInput)?;
        // SAFETY: `events.list` is `capacity` initialized `struct kevent`s, borrowed mutably for
        // the call, and the timeout is null or a live `struct timespec`.
        let ready = unsafe {
            kevent(
                self.queue.as_raw_fd(),
                core::ptr::null(),
                0,
                events.list.as_mut_ptr(),
                capacity,
                timeout_ptr,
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
