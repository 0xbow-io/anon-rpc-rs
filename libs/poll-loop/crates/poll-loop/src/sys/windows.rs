use std::io::ErrorKind;

pub(crate) type Raw = usize;

pub(crate) const POLLRDNORM: i16 = 0x100;
pub(crate) const POLLWRNORM: i16 = 0x10;
pub(crate) const POLLERR: i16 = 0x1;
pub(crate) const POLLHUP: i16 = 0x2;
pub(crate) const POLLNVAL: i16 = 0x4;

const READ_DONE: i16 = POLLRDNORM | POLLERR | POLLHUP | POLLNVAL;
const WRITE_DONE: i16 = POLLWRNORM | POLLERR | POLLHUP | POLLNVAL;

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct PollEntry {
    pub(crate) fd: usize,
    pub(crate) events: i16,
    pub(crate) revents: i16,
}

impl PollEntry {
    pub(crate) fn new(fd: Raw, read: bool, write: bool) -> Self {
        let mut events = 0;
        if read {
            events |= POLLRDNORM;
        }
        if write {
            events |= POLLWRNORM;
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
#[cfg_attr(
    target_arch = "x86",
    link(name = "ws2_32", kind = "raw-dylib", import_name_type = "undecorated")
)]
#[cfg_attr(not(target_arch = "x86"), link(name = "ws2_32", kind = "raw-dylib"))]
unsafe extern "system" {
    fn WSAPoll(entries: *mut PollEntry, count: u32, timeout_ms: i32) -> i32;
}
#[cfg(kani)]
use crate::proofs::system::WSAPoll;

pub(crate) fn wait(entries: &mut [PollEntry], timeout_ms: i32) -> Result<u32, ErrorKind> {
    let count = u32::try_from(entries.len()).map_err(|_| ErrorKind::InvalidInput)?;
    // SAFETY: `entries` is `count` initialized `WSAPOLLFD`s laid out as `winsock2.h` declares
    // them, borrowed mutably for the call, and `WSAPoll` writes only their `revents`.
    let ready = unsafe { WSAPoll(entries.as_mut_ptr(), count, timeout_ms) };
    answer(ready, count)
}

fn answer(ready: i32, count: u32) -> Result<u32, ErrorKind> {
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

#[cfg(windows)]
pub(crate) fn raw(socket: &impl std::os::windows::io::AsRawSocket) -> Option<Raw> {
    usize::try_from(socket.as_raw_socket()).ok()
}
