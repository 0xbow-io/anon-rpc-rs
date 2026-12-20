use core::ffi::{c_int, c_short};
use std::io::ErrorKind;

#[cfg(target_os = "linux")]
pub(crate) type Nfds = core::ffi::c_ulong;
#[cfg(not(target_os = "linux"))]
pub(crate) type Nfds = core::ffi::c_uint;

pub(crate) type Raw = c_int;

pub(crate) const POLLIN: c_short = 0x1;
pub(crate) const POLLOUT: c_short = 0x4;
pub(crate) const POLLERR: c_short = 0x8;
pub(crate) const POLLHUP: c_short = 0x10;
pub(crate) const POLLNVAL: c_short = 0x20;

const READ_DONE: c_short = POLLIN | POLLERR | POLLHUP | POLLNVAL;
const WRITE_DONE: c_short = POLLOUT | POLLERR | POLLHUP | POLLNVAL;

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct PollEntry {
    pub(crate) fd: c_int,
    pub(crate) events: c_short,
    pub(crate) revents: c_short,
}

impl PollEntry {
    pub(crate) fn new(fd: Raw, read: bool, write: bool) -> Self {
        let mut events = 0;
        if read {
            events |= POLLIN;
        }
        if write {
            events |= POLLOUT;
        }
        Self {
            fd,
            events,
            revents: 0,
        }
    }

    pub(crate) fn readable(self) -> bool {
        self.revents & READ_DONE != 0
    }

    pub(crate) fn writable(self) -> bool {
        self.revents & WRITE_DONE != 0
    }
}

#[cfg(not(kani))]
unsafe extern "C" {
    fn poll(entries: *mut PollEntry, count: Nfds, timeout_ms: c_int) -> c_int;
}
#[cfg(kani)]
use crate::proofs::system::poll;

pub(crate) fn wait(entries: &mut [PollEntry], timeout_ms: i32) -> Result<u32, ErrorKind> {
    let count = u32::try_from(entries.len()).map_err(|_| ErrorKind::InvalidInput)?;
    // SAFETY: `entries` is `count` initialized `struct pollfd`s laid out as `poll.h` declares
    // them, borrowed mutably for the call, and `poll` writes only their `revents`.
    let ready = unsafe { poll(entries.as_mut_ptr(), Nfds::from(count), timeout_ms) };
    answer(ready, count)
}

fn answer(ready: c_int, count: u32) -> Result<u32, ErrorKind> {
    if ready < 0 {
        return Err(last_error());
    }
    let ready = u32::try_from(ready).map_err(|_| ErrorKind::InvalidData)?;
    if ready > count {
        return Err(ErrorKind::InvalidData);
    }
    Ok(ready)
}

#[cfg(not(kani))]
fn last_error() -> ErrorKind {
    std::io::Error::last_os_error().kind()
}

#[cfg(kani)]
fn last_error() -> ErrorKind {
    ErrorKind::Other
}

#[cfg(unix)]
#[expect(
    clippy::unnecessary_wraps,
    reason = "one signature for both systems: Windows refuses a socket handle wider than a pointer"
)]
pub(crate) fn raw(socket: &impl std::os::fd::AsRawFd) -> Option<Raw> {
    Some(socket.as_raw_fd())
}
